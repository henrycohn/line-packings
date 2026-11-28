module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23926_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23926_11_start : Option (Grid 12) := box23926_11_startRows.map Grid.ofRows
theorem box23926_11_start_eq : (some (angleStart row23926Pattern row23926Cuts (208590549928640, 208959985835573))) = box23926_11_start := by decide +kernel

def box23926_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_11_start.bind (run row23926Orientation.signs 10 0x5021213032102130321042b6b062216021303210))).map Grid.toRows)
def box23926_11_gram0_run0 : Option (Grid 12) := box23926_11_gram0_run0Rows.map Grid.ofRows
theorem box23926_11_gram0_run0_eq : (box23926_11_start.bind (run row23926Orientation.signs 10 0x5021213032102130321042b6b062216021303210)) = box23926_11_gram0_run0 := by decide +kernel

theorem box23926_11_gram0_run : box23926_11_start.bind (run row23926Orientation.signs 10 0x5021213032102130321042b6b062216021303210) = box23926_11_gram0_run0 :=
  box23926_11_gram0_run0_eq

def box23926_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_11_gram0_run0 0 0 0 5 (169940964843122) false).map Grid.toRows)
def box23926_11_gram0_left : Option (Grid 12) := box23926_11_gram0_leftRows.map Grid.ofRows
theorem box23926_11_gram0_left_eq : splitChild? row23926Orientation.signs box23926_11_gram0_run0 0 0 0 5 (169940964843122) false = box23926_11_gram0_left := by decide +kernel

def box23926_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_11_gram0_run0 0 0 0 5 (169940964843122) true).map Grid.toRows)
def box23926_11_gram0_right : Option (Grid 12) := box23926_11_gram0_rightRows.map Grid.ofRows
theorem box23926_11_gram0_right_eq : splitChild? row23926Orientation.signs box23926_11_gram0_run0 0 0 0 5 (169940964843122) true = box23926_11_gram0_right := by decide +kernel

theorem box23926_11_gram2_run : box23926_11_gram0_right.bind (run row23926Orientation.signs 0 0x0) = box23926_11_gram0_right :=
  run_from_zero row23926Orientation.signs 0 box23926_11_gram0_right

def box23926_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_11_gram0_right 0 0 0 5 (189450475339347) false).map Grid.toRows)
def box23926_11_gram2_left : Option (Grid 12) := box23926_11_gram2_leftRows.map Grid.ofRows
theorem box23926_11_gram2_left_eq : splitChild? row23926Orientation.signs box23926_11_gram0_right 0 0 0 5 (189450475339347) false = box23926_11_gram2_left := by decide +kernel

def box23926_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_11_gram0_right 0 0 0 5 (189450475339347) true).map Grid.toRows)
def box23926_11_gram2_right : Option (Grid 12) := box23926_11_gram2_rightRows.map Grid.ofRows
theorem box23926_11_gram2_right_eq : splitChild? row23926Orientation.signs box23926_11_gram0_right 0 0 0 5 (189450475339347) true = box23926_11_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
