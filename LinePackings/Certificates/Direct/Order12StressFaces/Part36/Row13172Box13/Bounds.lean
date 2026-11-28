module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box13172_13_start : Option (Grid 12) := box13172_13_startRows.map Grid.ofRows
theorem box13172_13_start_eq : (some (angleStart row13172Pattern row13172Cuts (208590549928640, 208959985835573))) = box13172_13_start := by decide +kernel

def box13172_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6b085b7a26372a072))).map Grid.toRows)
def box13172_13_gram0_run0 : Option (Grid 12) := box13172_13_gram0_run0Rows.map Grid.ofRows
theorem box13172_13_gram0_run0_eq : (box13172_13_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6b085b7a26372a072)) = box13172_13_gram0_run0 := by decide +kernel

theorem box13172_13_gram0_run : box13172_13_start.bind (run row13172Orientation.signs 7 0x84b942a7a9b6b085b7a26372a072) = box13172_13_gram0_run0 :=
  box13172_13_gram0_run0_eq

def box13172_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram0_run0 0 0 3 10 (-126654381989656) false).map Grid.toRows)
def box13172_13_gram0_left : Option (Grid 12) := box13172_13_gram0_leftRows.map Grid.ofRows
theorem box13172_13_gram0_left_eq : splitChild? row13172Orientation.signs box13172_13_gram0_run0 0 0 3 10 (-126654381989656) false = box13172_13_gram0_left := by decide +kernel

def box13172_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram0_run0 0 0 3 10 (-126654381989656) true).map Grid.toRows)
def box13172_13_gram0_right : Option (Grid 12) := box13172_13_gram0_rightRows.map Grid.ofRows
theorem box13172_13_gram0_right_eq : splitChild? row13172Orientation.signs box13172_13_gram0_run0 0 0 3 10 (-126654381989656) true = box13172_13_gram0_right := by decide +kernel

theorem box13172_13_gram18_run : box13172_13_gram0_right.bind (run row13172Orientation.signs 0 0x0) = box13172_13_gram0_right :=
  run_from_zero row13172Orientation.signs 0 box13172_13_gram0_right

def box13172_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram0_right 0 0 3 4 (109235750797852) false).map Grid.toRows)
def box13172_13_gram18_left : Option (Grid 12) := box13172_13_gram18_leftRows.map Grid.ofRows
theorem box13172_13_gram18_left_eq : splitChild? row13172Orientation.signs box13172_13_gram0_right 0 0 3 4 (109235750797852) false = box13172_13_gram18_left := by decide +kernel

def box13172_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram0_right 0 0 3 4 (109235750797852) true).map Grid.toRows)
def box13172_13_gram18_right : Option (Grid 12) := box13172_13_gram18_rightRows.map Grid.ofRows
theorem box13172_13_gram18_right_eq : splitChild? row13172Orientation.signs box13172_13_gram0_right 0 0 3 4 (109235750797852) true = box13172_13_gram18_right := by decide +kernel

def box13172_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram18_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
def box13172_13_gram19_run0 : Option (Grid 12) := box13172_13_gram19_run0Rows.map Grid.ofRows
theorem box13172_13_gram19_run0_eq : (box13172_13_gram18_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_13_gram19_run0 := by decide +kernel

theorem box13172_13_gram19_run : box13172_13_gram18_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_13_gram19_run0 :=
  box13172_13_gram19_run0_eq

def box13172_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram19_run0 0 0 3 10 (-85501580066698) false).map Grid.toRows)
def box13172_13_gram19_left : Option (Grid 12) := box13172_13_gram19_leftRows.map Grid.ofRows
theorem box13172_13_gram19_left_eq : splitChild? row13172Orientation.signs box13172_13_gram19_run0 0 0 3 10 (-85501580066698) false = box13172_13_gram19_left := by decide +kernel

def box13172_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram19_run0 0 0 3 10 (-85501580066698) true).map Grid.toRows)
def box13172_13_gram19_right : Option (Grid 12) := box13172_13_gram19_rightRows.map Grid.ofRows
theorem box13172_13_gram19_right_eq : splitChild? row13172Orientation.signs box13172_13_gram19_run0 0 0 3 10 (-85501580066698) true = box13172_13_gram19_right := by decide +kernel

theorem box13172_13_gram20_run : box13172_13_gram19_left.bind (run row13172Orientation.signs 0 0x0) = box13172_13_gram19_left :=
  run_from_zero row13172Orientation.signs 0 box13172_13_gram19_left

def box13172_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram19_left 0 0 3 4 (68459021450090) false).map Grid.toRows)
def box13172_13_gram20_left : Option (Grid 12) := box13172_13_gram20_leftRows.map Grid.ofRows
theorem box13172_13_gram20_left_eq : splitChild? row13172Orientation.signs box13172_13_gram19_left 0 0 3 4 (68459021450090) false = box13172_13_gram20_left := by decide +kernel

def box13172_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram19_left 0 0 3 4 (68459021450090) true).map Grid.toRows)
def box13172_13_gram20_right : Option (Grid 12) := box13172_13_gram20_rightRows.map Grid.ofRows
theorem box13172_13_gram20_right_eq : splitChild? row13172Orientation.signs box13172_13_gram19_left 0 0 3 4 (68459021450090) true = box13172_13_gram20_right := by decide +kernel

def box13172_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031))).map Grid.toRows)
def box13172_13_gram30_run0 : Option (Grid 12) := box13172_13_gram30_run0Rows.map Grid.ofRows
theorem box13172_13_gram30_run0_eq : (box13172_13_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031)) = box13172_13_gram30_run0 := by decide +kernel

theorem box13172_13_gram30_run : box13172_13_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031) = box13172_13_gram30_run0 :=
  box13172_13_gram30_run0_eq

def box13172_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram30_run0 0 0 3 10 (-106077981028177) false).map Grid.toRows)
def box13172_13_gram30_left : Option (Grid 12) := box13172_13_gram30_leftRows.map Grid.ofRows
theorem box13172_13_gram30_left_eq : splitChild? row13172Orientation.signs box13172_13_gram30_run0 0 0 3 10 (-106077981028177) false = box13172_13_gram30_left := by decide +kernel

def box13172_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram30_run0 0 0 3 10 (-106077981028177) true).map Grid.toRows)
def box13172_13_gram30_right : Option (Grid 12) := box13172_13_gram30_rightRows.map Grid.ofRows
theorem box13172_13_gram30_right_eq : splitChild? row13172Orientation.signs box13172_13_gram30_run0 0 0 3 10 (-106077981028177) true = box13172_13_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
