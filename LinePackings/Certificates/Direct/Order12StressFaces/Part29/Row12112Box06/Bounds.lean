module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (204896190859312, 205080908812778)))).map Grid.toRows)
def box12112_6_start : Option (Grid 12) := box12112_6_startRows.map Grid.ofRows
theorem box12112_6_start_eq : (some (angleStart row12112Pattern row12112Cuts (204896190859312, 205080908812778))) = box12112_6_start := by decide +kernel

def box12112_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_start.bind (run row12112Orientation.signs 2 0xb3874031))).map Grid.toRows)
def box12112_6_gram0_run0 : Option (Grid 12) := box12112_6_gram0_run0Rows.map Grid.ofRows
theorem box12112_6_gram0_run0_eq : (box12112_6_start.bind (run row12112Orientation.signs 2 0xb3874031)) = box12112_6_gram0_run0 := by decide +kernel

theorem box12112_6_gram0_run : box12112_6_start.bind (run row12112Orientation.signs 2 0xb3874031) = box12112_6_gram0_run0 :=
  box12112_6_gram0_run0_eq

def box12112_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_run0 0 0 3 6 (11857051386660) false).map Grid.toRows)
def box12112_6_gram0_left : Option (Grid 12) := box12112_6_gram0_leftRows.map Grid.ofRows
theorem box12112_6_gram0_left_eq : splitChild? row12112Orientation.signs box12112_6_gram0_run0 0 0 3 6 (11857051386660) false = box12112_6_gram0_left := by decide +kernel

def box12112_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_run0 0 0 3 6 (11857051386660) true).map Grid.toRows)
def box12112_6_gram0_right : Option (Grid 12) := box12112_6_gram0_rightRows.map Grid.ofRows
theorem box12112_6_gram0_right_eq : splitChild? row12112Orientation.signs box12112_6_gram0_run0 0 0 3 6 (11857051386660) true = box12112_6_gram0_right := by decide +kernel

theorem box12112_6_gram1_run : box12112_6_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram0_left

def box12112_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_left 0 0 3 6 (-84754877326399) false).map Grid.toRows)
def box12112_6_gram1_left : Option (Grid 12) := box12112_6_gram1_leftRows.map Grid.ofRows
theorem box12112_6_gram1_left_eq : splitChild? row12112Orientation.signs box12112_6_gram0_left 0 0 3 6 (-84754877326399) false = box12112_6_gram1_left := by decide +kernel

def box12112_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_left 0 0 3 6 (-84754877326399) true).map Grid.toRows)
def box12112_6_gram1_right : Option (Grid 12) := box12112_6_gram1_rightRows.map Grid.ofRows
theorem box12112_6_gram1_right_eq : splitChild? row12112Orientation.signs box12112_6_gram0_left 0 0 3 6 (-84754877326399) true = box12112_6_gram1_right := by decide +kernel

theorem box12112_6_gram55_run : box12112_6_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram1_right

def box12112_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram1_right 0 0 2 8 (-110954586984710) false).map Grid.toRows)
def box12112_6_gram55_left : Option (Grid 12) := box12112_6_gram55_leftRows.map Grid.ofRows
theorem box12112_6_gram55_left_eq : splitChild? row12112Orientation.signs box12112_6_gram1_right 0 0 2 8 (-110954586984710) false = box12112_6_gram55_left := by decide +kernel

def box12112_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram1_right 0 0 2 8 (-110954586984710) true).map Grid.toRows)
def box12112_6_gram55_right : Option (Grid 12) := box12112_6_gram55_rightRows.map Grid.ofRows
theorem box12112_6_gram55_right_eq : splitChild? row12112Orientation.signs box12112_6_gram1_right 0 0 2 8 (-110954586984710) true = box12112_6_gram55_right := by decide +kernel

def box12112_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram55_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_6_gram56_run0 : Option (Grid 12) := box12112_6_gram56_run0Rows.map Grid.ofRows
theorem box12112_6_gram56_run0_eq : (box12112_6_gram55_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_6_gram56_run0 := by decide +kernel

theorem box12112_6_gram56_run : box12112_6_gram55_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_6_gram56_run0 :=
  box12112_6_gram56_run0_eq

def box12112_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram56_run0 0 0 2 3 (77487757679896) false).map Grid.toRows)
def box12112_6_gram56_left : Option (Grid 12) := box12112_6_gram56_leftRows.map Grid.ofRows
theorem box12112_6_gram56_left_eq : splitChild? row12112Orientation.signs box12112_6_gram56_run0 0 0 2 3 (77487757679896) false = box12112_6_gram56_left := by decide +kernel

def box12112_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram56_run0 0 0 2 3 (77487757679896) true).map Grid.toRows)
def box12112_6_gram56_right : Option (Grid 12) := box12112_6_gram56_rightRows.map Grid.ofRows
theorem box12112_6_gram56_right_eq : splitChild? row12112Orientation.signs box12112_6_gram56_run0 0 0 2 3 (77487757679896) true = box12112_6_gram56_right := by decide +kernel

def box12112_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_6_gram57_run0 : Option (Grid 12) := box12112_6_gram57_run0Rows.map Grid.ofRows
theorem box12112_6_gram57_run0_eq : (box12112_6_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_6_gram57_run0 := by decide +kernel

theorem box12112_6_gram57_run : box12112_6_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_6_gram57_run0 :=
  box12112_6_gram57_run0_eq

def box12112_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram57_run0 0 0 3 6 (-36448912969870) false).map Grid.toRows)
def box12112_6_gram57_left : Option (Grid 12) := box12112_6_gram57_leftRows.map Grid.ofRows
theorem box12112_6_gram57_left_eq : splitChild? row12112Orientation.signs box12112_6_gram57_run0 0 0 3 6 (-36448912969870) false = box12112_6_gram57_left := by decide +kernel

def box12112_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram57_run0 0 0 3 6 (-36448912969870) true).map Grid.toRows)
def box12112_6_gram57_right : Option (Grid 12) := box12112_6_gram57_rightRows.map Grid.ofRows
theorem box12112_6_gram57_right_eq : splitChild? row12112Orientation.signs box12112_6_gram57_run0 0 0 3 6 (-36448912969870) true = box12112_6_gram57_right := by decide +kernel

def box12112_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_6_gram111_run0 : Option (Grid 12) := box12112_6_gram111_run0Rows.map Grid.ofRows
theorem box12112_6_gram111_run0_eq : (box12112_6_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_6_gram111_run0 := by decide +kernel

theorem box12112_6_gram111_run : box12112_6_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_6_gram111_run0 :=
  box12112_6_gram111_run0_eq

def box12112_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_run0 0 0 2 8 (-158017747898744) false).map Grid.toRows)
def box12112_6_gram111_left : Option (Grid 12) := box12112_6_gram111_leftRows.map Grid.ofRows
theorem box12112_6_gram111_left_eq : splitChild? row12112Orientation.signs box12112_6_gram111_run0 0 0 2 8 (-158017747898744) false = box12112_6_gram111_left := by decide +kernel

def box12112_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_run0 0 0 2 8 (-158017747898744) true).map Grid.toRows)
def box12112_6_gram111_right : Option (Grid 12) := box12112_6_gram111_rightRows.map Grid.ofRows
theorem box12112_6_gram111_right_eq : splitChild? row12112Orientation.signs box12112_6_gram111_run0 0 0 2 8 (-158017747898744) true = box12112_6_gram111_right := by decide +kernel

theorem box12112_6_gram145_run : box12112_6_gram111_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram111_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram111_right

def box12112_6_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_right 0 0 2 3 (47158011418269) false).map Grid.toRows)
def box12112_6_gram145_left : Option (Grid 12) := box12112_6_gram145_leftRows.map Grid.ofRows
theorem box12112_6_gram145_left_eq : splitChild? row12112Orientation.signs box12112_6_gram111_right 0 0 2 3 (47158011418269) false = box12112_6_gram145_left := by decide +kernel

def box12112_6_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram111_right 0 0 2 3 (47158011418269) true).map Grid.toRows)
def box12112_6_gram145_right : Option (Grid 12) := box12112_6_gram145_rightRows.map Grid.ofRows
theorem box12112_6_gram145_right_eq : splitChild? row12112Orientation.signs box12112_6_gram111_right 0 0 2 3 (47158011418269) true = box12112_6_gram145_right := by decide +kernel

theorem box12112_6_gram191_run : box12112_6_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram55_right

def box12112_6_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram55_right 0 0 2 3 (83057140414068) false).map Grid.toRows)
def box12112_6_gram191_left : Option (Grid 12) := box12112_6_gram191_leftRows.map Grid.ofRows
theorem box12112_6_gram191_left_eq : splitChild? row12112Orientation.signs box12112_6_gram55_right 0 0 2 3 (83057140414068) false = box12112_6_gram191_left := by decide +kernel

def box12112_6_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram55_right 0 0 2 3 (83057140414068) true).map Grid.toRows)
def box12112_6_gram191_right : Option (Grid 12) := box12112_6_gram191_rightRows.map Grid.ofRows
theorem box12112_6_gram191_right_eq : splitChild? row12112Orientation.signs box12112_6_gram55_right 0 0 2 3 (83057140414068) true = box12112_6_gram191_right := by decide +kernel

def box12112_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram191_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_6_gram192_run0 : Option (Grid 12) := box12112_6_gram192_run0Rows.map Grid.ofRows
theorem box12112_6_gram192_run0_eq : (box12112_6_gram191_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_6_gram192_run0 := by decide +kernel

theorem box12112_6_gram192_run : box12112_6_gram191_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_6_gram192_run0 :=
  box12112_6_gram192_run0_eq

def box12112_6_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram192_run0 0 0 3 6 (-36448912969870) false).map Grid.toRows)
def box12112_6_gram192_left : Option (Grid 12) := box12112_6_gram192_leftRows.map Grid.ofRows
theorem box12112_6_gram192_left_eq : splitChild? row12112Orientation.signs box12112_6_gram192_run0 0 0 3 6 (-36448912969870) false = box12112_6_gram192_left := by decide +kernel

def box12112_6_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram192_run0 0 0 3 6 (-36448912969870) true).map Grid.toRows)
def box12112_6_gram192_right : Option (Grid 12) := box12112_6_gram192_rightRows.map Grid.ofRows
theorem box12112_6_gram192_right_eq : splitChild? row12112Orientation.signs box12112_6_gram192_run0 0 0 3 6 (-36448912969870) true = box12112_6_gram192_right := by decide +kernel

theorem box12112_6_gram288_run : box12112_6_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram0_right

def box12112_6_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_right 0 0 3 6 (108468980099719) false).map Grid.toRows)
def box12112_6_gram288_left : Option (Grid 12) := box12112_6_gram288_leftRows.map Grid.ofRows
theorem box12112_6_gram288_left_eq : splitChild? row12112Orientation.signs box12112_6_gram0_right 0 0 3 6 (108468980099719) false = box12112_6_gram288_left := by decide +kernel

def box12112_6_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram0_right 0 0 3 6 (108468980099719) true).map Grid.toRows)
def box12112_6_gram288_right : Option (Grid 12) := box12112_6_gram288_rightRows.map Grid.ofRows
theorem box12112_6_gram288_right_eq : splitChild? row12112Orientation.signs box12112_6_gram0_right 0 0 3 6 (108468980099719) true = box12112_6_gram288_right := by decide +kernel

theorem box12112_6_gram289_run : box12112_6_gram288_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram288_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram288_left

def box12112_6_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram288_left 0 0 2 8 (-110954586984710) false).map Grid.toRows)
def box12112_6_gram289_left : Option (Grid 12) := box12112_6_gram289_leftRows.map Grid.ofRows
theorem box12112_6_gram289_left_eq : splitChild? row12112Orientation.signs box12112_6_gram288_left 0 0 2 8 (-110954586984710) false = box12112_6_gram289_left := by decide +kernel

def box12112_6_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram288_left 0 0 2 8 (-110954586984710) true).map Grid.toRows)
def box12112_6_gram289_right : Option (Grid 12) := box12112_6_gram289_rightRows.map Grid.ofRows
theorem box12112_6_gram289_right_eq : splitChild? row12112Orientation.signs box12112_6_gram288_left 0 0 2 8 (-110954586984710) true = box12112_6_gram289_right := by decide +kernel

def box12112_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram289_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_6_gram290_run0 : Option (Grid 12) := box12112_6_gram290_run0Rows.map Grid.ofRows
theorem box12112_6_gram290_run0_eq : (box12112_6_gram289_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_6_gram290_run0 := by decide +kernel

theorem box12112_6_gram290_run : box12112_6_gram289_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_6_gram290_run0 :=
  box12112_6_gram290_run0_eq

def box12112_6_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram290_run0 0 0 2 3 (77487757679896) false).map Grid.toRows)
def box12112_6_gram290_left : Option (Grid 12) := box12112_6_gram290_leftRows.map Grid.ofRows
theorem box12112_6_gram290_left_eq : splitChild? row12112Orientation.signs box12112_6_gram290_run0 0 0 2 3 (77487757679896) false = box12112_6_gram290_left := by decide +kernel

def box12112_6_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram290_run0 0 0 2 3 (77487757679896) true).map Grid.toRows)
def box12112_6_gram290_right : Option (Grid 12) := box12112_6_gram290_rightRows.map Grid.ofRows
theorem box12112_6_gram290_right_eq : splitChild? row12112Orientation.signs box12112_6_gram290_run0 0 0 2 3 (77487757679896) true = box12112_6_gram290_right := by decide +kernel

theorem box12112_6_gram291_run : box12112_6_gram290_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram290_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram290_left

def box12112_6_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram290_left 0 0 3 6 (60163015743189) false).map Grid.toRows)
def box12112_6_gram291_left : Option (Grid 12) := box12112_6_gram291_leftRows.map Grid.ofRows
theorem box12112_6_gram291_left_eq : splitChild? row12112Orientation.signs box12112_6_gram290_left 0 0 3 6 (60163015743189) false = box12112_6_gram291_left := by decide +kernel

def box12112_6_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram290_left 0 0 3 6 (60163015743189) true).map Grid.toRows)
def box12112_6_gram291_right : Option (Grid 12) := box12112_6_gram291_rightRows.map Grid.ofRows
theorem box12112_6_gram291_right_eq : splitChild? row12112Orientation.signs box12112_6_gram290_left 0 0 3 6 (60163015743189) true = box12112_6_gram291_right := by decide +kernel

def box12112_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram291_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_6_gram292_run0 : Option (Grid 12) := box12112_6_gram292_run0Rows.map Grid.ofRows
theorem box12112_6_gram292_run0_eq : (box12112_6_gram291_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_6_gram292_run0 := by decide +kernel

theorem box12112_6_gram292_run : box12112_6_gram291_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_6_gram292_run0 :=
  box12112_6_gram292_run0_eq

def box12112_6_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram292_run0 0 0 2 8 (-158017747898744) false).map Grid.toRows)
def box12112_6_gram292_left : Option (Grid 12) := box12112_6_gram292_leftRows.map Grid.ofRows
theorem box12112_6_gram292_left_eq : splitChild? row12112Orientation.signs box12112_6_gram292_run0 0 0 2 8 (-158017747898744) false = box12112_6_gram292_left := by decide +kernel

def box12112_6_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram292_run0 0 0 2 8 (-158017747898744) true).map Grid.toRows)
def box12112_6_gram292_right : Option (Grid 12) := box12112_6_gram292_rightRows.map Grid.ofRows
theorem box12112_6_gram292_right_eq : splitChild? row12112Orientation.signs box12112_6_gram292_run0 0 0 2 8 (-158017747898744) true = box12112_6_gram292_right := by decide +kernel

theorem box12112_6_gram419_run : box12112_6_gram289_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram289_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram289_right

def box12112_6_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram289_right 0 0 2 3 (83223302190753) false).map Grid.toRows)
def box12112_6_gram419_left : Option (Grid 12) := box12112_6_gram419_leftRows.map Grid.ofRows
theorem box12112_6_gram419_left_eq : splitChild? row12112Orientation.signs box12112_6_gram289_right 0 0 2 3 (83223302190753) false = box12112_6_gram419_left := by decide +kernel

def box12112_6_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram289_right 0 0 2 3 (83223302190753) true).map Grid.toRows)
def box12112_6_gram419_right : Option (Grid 12) := box12112_6_gram419_rightRows.map Grid.ofRows
theorem box12112_6_gram419_right_eq : splitChild? row12112Orientation.signs box12112_6_gram289_right 0 0 2 3 (83223302190753) true = box12112_6_gram419_right := by decide +kernel

theorem box12112_6_gram478_run : box12112_6_gram288_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram288_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram288_right

def box12112_6_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram288_right 0 0 2 8 (-110954586984710) false).map Grid.toRows)
def box12112_6_gram478_left : Option (Grid 12) := box12112_6_gram478_leftRows.map Grid.ofRows
theorem box12112_6_gram478_left_eq : splitChild? row12112Orientation.signs box12112_6_gram288_right 0 0 2 8 (-110954586984710) false = box12112_6_gram478_left := by decide +kernel

def box12112_6_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram288_right 0 0 2 8 (-110954586984710) true).map Grid.toRows)
def box12112_6_gram478_right : Option (Grid 12) := box12112_6_gram478_rightRows.map Grid.ofRows
theorem box12112_6_gram478_right_eq : splitChild? row12112Orientation.signs box12112_6_gram288_right 0 0 2 8 (-110954586984710) true = box12112_6_gram478_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
