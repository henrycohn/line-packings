module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box18909_3_start : Option (Grid 12) := box18909_3_startRows.map Grid.ofRows
theorem box18909_3_start_eq : (some (angleStart row18909Pattern row18909Cuts (204896190859312, 205265626766245))) = box18909_3_start := by decide +kernel

def box18909_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17532519531438021303210))).map Grid.toRows)
def box18909_3_gram0_run0 : Option (Grid 12) := box18909_3_gram0_run0Rows.map Grid.ofRows
theorem box18909_3_gram0_run0_eq : (box18909_3_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17532519531438021303210)) = box18909_3_gram0_run0 := by decide +kernel

theorem box18909_3_gram0_run : box18909_3_start.bind (run row18909Orientation.signs 14 0x21303210215332102153213032102153a17532519531438021303210) = box18909_3_gram0_run0 :=
  box18909_3_gram0_run0_eq

def box18909_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram0_run0 0 0 5 9 (51961886253140) false).map Grid.toRows)
def box18909_3_gram0_left : Option (Grid 12) := box18909_3_gram0_leftRows.map Grid.ofRows
theorem box18909_3_gram0_left_eq : splitChild? row18909Orientation.signs box18909_3_gram0_run0 0 0 5 9 (51961886253140) false = box18909_3_gram0_left := by decide +kernel

def box18909_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram0_run0 0 0 5 9 (51961886253140) true).map Grid.toRows)
def box18909_3_gram0_right : Option (Grid 12) := box18909_3_gram0_rightRows.map Grid.ofRows
theorem box18909_3_gram0_right_eq : splitChild? row18909Orientation.signs box18909_3_gram0_run0 0 0 5 9 (51961886253140) true = box18909_3_gram0_right := by decide +kernel

def box18909_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram0_left.bind (run row18909Orientation.signs 15 0x421032107253215321303210215360525021213032102153935121303210))).map Grid.toRows)
def box18909_3_gram1_run0 : Option (Grid 12) := box18909_3_gram1_run0Rows.map Grid.ofRows
theorem box18909_3_gram1_run0_eq : (box18909_3_gram0_left.bind (run row18909Orientation.signs 15 0x421032107253215321303210215360525021213032102153935121303210)) = box18909_3_gram1_run0 := by decide +kernel

theorem box18909_3_gram1_run : box18909_3_gram0_left.bind (run row18909Orientation.signs 15 0x421032107253215321303210215360525021213032102153935121303210) = box18909_3_gram1_run0 :=
  box18909_3_gram1_run0_eq

def box18909_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram1_run0 0 0 3 9 (-96812799609884) false).map Grid.toRows)
def box18909_3_gram1_left : Option (Grid 12) := box18909_3_gram1_leftRows.map Grid.ofRows
theorem box18909_3_gram1_left_eq : splitChild? row18909Orientation.signs box18909_3_gram1_run0 0 0 3 9 (-96812799609884) false = box18909_3_gram1_left := by decide +kernel

def box18909_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram1_run0 0 0 3 9 (-96812799609884) true).map Grid.toRows)
def box18909_3_gram1_right : Option (Grid 12) := box18909_3_gram1_rightRows.map Grid.ofRows
theorem box18909_3_gram1_right_eq : splitChild? row18909Orientation.signs box18909_3_gram1_run0 0 0 3 9 (-96812799609884) true = box18909_3_gram1_right := by decide +kernel

theorem box18909_3_gram21_run : box18909_3_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram1_right

def box18909_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram1_right 0 0 1 9 (80059178814853) false).map Grid.toRows)
def box18909_3_gram21_left : Option (Grid 12) := box18909_3_gram21_leftRows.map Grid.ofRows
theorem box18909_3_gram21_left_eq : splitChild? row18909Orientation.signs box18909_3_gram1_right 0 0 1 9 (80059178814853) false = box18909_3_gram21_left := by decide +kernel

def box18909_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram1_right 0 0 1 9 (80059178814853) true).map Grid.toRows)
def box18909_3_gram21_right : Option (Grid 12) := box18909_3_gram21_rightRows.map Grid.ofRows
theorem box18909_3_gram21_right_eq : splitChild? row18909Orientation.signs box18909_3_gram1_right 0 0 1 9 (80059178814853) true = box18909_3_gram21_right := by decide +kernel

def box18909_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram21_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_3_gram22_run0 : Option (Grid 12) := box18909_3_gram22_run0Rows.map Grid.ofRows
theorem box18909_3_gram22_run0_eq : (box18909_3_gram21_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_3_gram22_run0 := by decide +kernel

theorem box18909_3_gram22_run : box18909_3_gram21_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_3_gram22_run0 :=
  box18909_3_gram22_run0_eq

def box18909_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_run0 0 0 5 9 (-4831910175250) false).map Grid.toRows)
def box18909_3_gram22_left : Option (Grid 12) := box18909_3_gram22_leftRows.map Grid.ofRows
theorem box18909_3_gram22_left_eq : splitChild? row18909Orientation.signs box18909_3_gram22_run0 0 0 5 9 (-4831910175250) false = box18909_3_gram22_left := by decide +kernel

def box18909_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_run0 0 0 5 9 (-4831910175250) true).map Grid.toRows)
def box18909_3_gram22_right : Option (Grid 12) := box18909_3_gram22_rightRows.map Grid.ofRows
theorem box18909_3_gram22_right_eq : splitChild? row18909Orientation.signs box18909_3_gram22_run0 0 0 5 9 (-4831910175250) true = box18909_3_gram22_right := by decide +kernel

def box18909_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_3_gram82_run0 : Option (Grid 12) := box18909_3_gram82_run0Rows.map Grid.ofRows
theorem box18909_3_gram82_run0_eq : (box18909_3_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210)) = box18909_3_gram82_run0 := by decide +kernel

theorem box18909_3_gram82_run : box18909_3_gram0_right.bind (run row18909Orientation.signs 18 0x605250218230213042103210215321303210215321303210215321303210215321303210) = box18909_3_gram82_run0 :=
  box18909_3_gram82_run0_eq

def box18909_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram82_run0 0 0 3 9 (-111046945961444) false).map Grid.toRows)
def box18909_3_gram82_left : Option (Grid 12) := box18909_3_gram82_leftRows.map Grid.ofRows
theorem box18909_3_gram82_left_eq : splitChild? row18909Orientation.signs box18909_3_gram82_run0 0 0 3 9 (-111046945961444) false = box18909_3_gram82_left := by decide +kernel

def box18909_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram82_run0 0 0 3 9 (-111046945961444) true).map Grid.toRows)
def box18909_3_gram82_right : Option (Grid 12) := box18909_3_gram82_rightRows.map Grid.ofRows
theorem box18909_3_gram82_right_eq : splitChild? row18909Orientation.signs box18909_3_gram82_run0 0 0 3 9 (-111046945961444) true = box18909_3_gram82_right := by decide +kernel

theorem box18909_3_gram110_run : box18909_3_gram82_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram82_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram82_right

def box18909_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram82_right 0 0 5 9 (127855421039961) false).map Grid.toRows)
def box18909_3_gram110_left : Option (Grid 12) := box18909_3_gram110_leftRows.map Grid.ofRows
theorem box18909_3_gram110_left_eq : splitChild? row18909Orientation.signs box18909_3_gram82_right 0 0 5 9 (127855421039961) false = box18909_3_gram110_left := by decide +kernel

def box18909_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram82_right 0 0 5 9 (127855421039961) true).map Grid.toRows)
def box18909_3_gram110_right : Option (Grid 12) := box18909_3_gram110_rightRows.map Grid.ofRows
theorem box18909_3_gram110_right_eq : splitChild? row18909Orientation.signs box18909_3_gram82_right 0 0 5 9 (127855421039961) true = box18909_3_gram110_right := by decide +kernel

theorem box18909_3_gram111_run : box18909_3_gram110_left.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram110_left :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram110_left

def box18909_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram110_left 0 0 1 9 (80059178814853) false).map Grid.toRows)
def box18909_3_gram111_left : Option (Grid 12) := box18909_3_gram111_leftRows.map Grid.ofRows
theorem box18909_3_gram111_left_eq : splitChild? row18909Orientation.signs box18909_3_gram110_left 0 0 1 9 (80059178814853) false = box18909_3_gram111_left := by decide +kernel

def box18909_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram110_left 0 0 1 9 (80059178814853) true).map Grid.toRows)
def box18909_3_gram111_right : Option (Grid 12) := box18909_3_gram111_rightRows.map Grid.ofRows
theorem box18909_3_gram111_right_eq : splitChild? row18909Orientation.signs box18909_3_gram110_left 0 0 1 9 (80059178814853) true = box18909_3_gram111_right := by decide +kernel

theorem box18909_3_gram141_run : box18909_3_gram111_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram111_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram111_right

def box18909_3_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram111_right 0 0 3 9 (-63937605559043) false).map Grid.toRows)
def box18909_3_gram141_left : Option (Grid 12) := box18909_3_gram141_leftRows.map Grid.ofRows
theorem box18909_3_gram141_left_eq : splitChild? row18909Orientation.signs box18909_3_gram111_right 0 0 3 9 (-63937605559043) false = box18909_3_gram141_left := by decide +kernel

def box18909_3_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram111_right 0 0 3 9 (-63937605559043) true).map Grid.toRows)
def box18909_3_gram141_right : Option (Grid 12) := box18909_3_gram141_rightRows.map Grid.ofRows
theorem box18909_3_gram141_right_eq : splitChild? row18909Orientation.signs box18909_3_gram111_right 0 0 3 9 (-63937605559043) true = box18909_3_gram141_right := by decide +kernel

theorem box18909_3_gram190_run : box18909_3_gram110_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram110_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram110_right

def box18909_3_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram110_right 0 0 1 9 (80059178814853) false).map Grid.toRows)
def box18909_3_gram190_left : Option (Grid 12) := box18909_3_gram190_leftRows.map Grid.ofRows
theorem box18909_3_gram190_left_eq : splitChild? row18909Orientation.signs box18909_3_gram110_right 0 0 1 9 (80059178814853) false = box18909_3_gram190_left := by decide +kernel

def box18909_3_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram110_right 0 0 1 9 (80059178814853) true).map Grid.toRows)
def box18909_3_gram190_right : Option (Grid 12) := box18909_3_gram190_rightRows.map Grid.ofRows
theorem box18909_3_gram190_right_eq : splitChild? row18909Orientation.signs box18909_3_gram110_right 0 0 1 9 (80059178814853) true = box18909_3_gram190_right := by decide +kernel

theorem box18909_3_gram196_run : box18909_3_gram190_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram190_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram190_right

def box18909_3_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram190_right 0 0 3 9 (-63937605559043) false).map Grid.toRows)
def box18909_3_gram196_left : Option (Grid 12) := box18909_3_gram196_leftRows.map Grid.ofRows
theorem box18909_3_gram196_left_eq : splitChild? row18909Orientation.signs box18909_3_gram190_right 0 0 3 9 (-63937605559043) false = box18909_3_gram196_left := by decide +kernel

def box18909_3_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram190_right 0 0 3 9 (-63937605559043) true).map Grid.toRows)
def box18909_3_gram196_right : Option (Grid 12) := box18909_3_gram196_rightRows.map Grid.ofRows
theorem box18909_3_gram196_right_eq : splitChild? row18909Orientation.signs box18909_3_gram190_right 0 0 3 9 (-63937605559043) true = box18909_3_gram196_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
