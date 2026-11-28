module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27785_9_start : Option (Grid 12) := box27785_9_startRows.map Grid.ofRows
theorem box27785_9_start_eq : (some (angleStart row27785Pattern row27785Cuts (207112806300908, 207482242207841))) = box27785_9_start := by decide +kernel

def box27785_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_start.bind (run row27785Orientation.signs 11 0xb27676b28430321042b7b27676b28271439021303210))).map Grid.toRows)
def box27785_9_gram0_run0 : Option (Grid 12) := box27785_9_gram0_run0Rows.map Grid.ofRows
theorem box27785_9_gram0_run0_eq : (box27785_9_start.bind (run row27785Orientation.signs 11 0xb27676b28430321042b7b27676b28271439021303210)) = box27785_9_gram0_run0 := by decide +kernel

theorem box27785_9_gram0_run : box27785_9_start.bind (run row27785Orientation.signs 11 0xb27676b28430321042b7b27676b28271439021303210) = box27785_9_gram0_run0 :=
  box27785_9_gram0_run0_eq

def box27785_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram0_run0 0 0 4 8 (-108180109921838) false).map Grid.toRows)
def box27785_9_gram0_left : Option (Grid 12) := box27785_9_gram0_leftRows.map Grid.ofRows
theorem box27785_9_gram0_left_eq : splitChild? row27785Orientation.signs box27785_9_gram0_run0 0 0 4 8 (-108180109921838) false = box27785_9_gram0_left := by decide +kernel

def box27785_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram0_run0 0 0 4 8 (-108180109921838) true).map Grid.toRows)
def box27785_9_gram0_right : Option (Grid 12) := box27785_9_gram0_rightRows.map Grid.ofRows
theorem box27785_9_gram0_right_eq : splitChild? row27785Orientation.signs box27785_9_gram0_run0 0 0 4 8 (-108180109921838) true = box27785_9_gram0_right := by decide +kernel

theorem box27785_9_gram10_run : box27785_9_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_9_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_9_gram0_right

def box27785_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram0_right 0 0 3 4 (125527375996922) false).map Grid.toRows)
def box27785_9_gram10_left : Option (Grid 12) := box27785_9_gram10_leftRows.map Grid.ofRows
theorem box27785_9_gram10_left_eq : splitChild? row27785Orientation.signs box27785_9_gram0_right 0 0 3 4 (125527375996922) false = box27785_9_gram10_left := by decide +kernel

def box27785_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram0_right 0 0 3 4 (125527375996922) true).map Grid.toRows)
def box27785_9_gram10_right : Option (Grid 12) := box27785_9_gram10_rightRows.map Grid.ofRows
theorem box27785_9_gram10_right_eq : splitChild? row27785Orientation.signs box27785_9_gram0_right 0 0 3 4 (125527375996922) true = box27785_9_gram10_right := by decide +kernel

theorem box27785_9_gram11_run : box27785_9_gram10_left.bind (run row27785Orientation.signs 0 0x0) = box27785_9_gram10_left :=
  run_from_zero row27785Orientation.signs 0 box27785_9_gram10_left

def box27785_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram10_left 0 0 4 8 (-65748758391876) false).map Grid.toRows)
def box27785_9_gram11_left : Option (Grid 12) := box27785_9_gram11_leftRows.map Grid.ofRows
theorem box27785_9_gram11_left_eq : splitChild? row27785Orientation.signs box27785_9_gram10_left 0 0 4 8 (-65748758391876) false = box27785_9_gram11_left := by decide +kernel

def box27785_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram10_left 0 0 4 8 (-65748758391876) true).map Grid.toRows)
def box27785_9_gram11_right : Option (Grid 12) := box27785_9_gram11_rightRows.map Grid.ofRows
theorem box27785_9_gram11_right_eq : splitChild? row27785Orientation.signs box27785_9_gram10_left 0 0 4 8 (-65748758391876) true = box27785_9_gram11_right := by decide +kernel

theorem box27785_9_gram12_run : box27785_9_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_9_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_9_gram11_left

def box27785_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram11_left 0 0 3 4 (86532592208136) false).map Grid.toRows)
def box27785_9_gram12_left : Option (Grid 12) := box27785_9_gram12_leftRows.map Grid.ofRows
theorem box27785_9_gram12_left_eq : splitChild? row27785Orientation.signs box27785_9_gram11_left 0 0 3 4 (86532592208136) false = box27785_9_gram12_left := by decide +kernel

def box27785_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram11_left 0 0 3 4 (86532592208136) true).map Grid.toRows)
def box27785_9_gram12_right : Option (Grid 12) := box27785_9_gram12_rightRows.map Grid.ofRows
theorem box27785_9_gram12_right_eq : splitChild? row27785Orientation.signs box27785_9_gram11_left 0 0 3 4 (86532592208136) true = box27785_9_gram12_right := by decide +kernel

def box27785_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143))).map Grid.toRows)
def box27785_9_gram22_run0 : Option (Grid 12) := box27785_9_gram22_run0Rows.map Grid.ofRows
theorem box27785_9_gram22_run0_eq : (box27785_9_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143)) = box27785_9_gram22_run0 := by decide +kernel

theorem box27785_9_gram22_run : box27785_9_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143) = box27785_9_gram22_run0 :=
  box27785_9_gram22_run0_eq

def box27785_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram22_run0 0 0 4 8 (-86964434156857) false).map Grid.toRows)
def box27785_9_gram22_left : Option (Grid 12) := box27785_9_gram22_leftRows.map Grid.ofRows
theorem box27785_9_gram22_left_eq : splitChild? row27785Orientation.signs box27785_9_gram22_run0 0 0 4 8 (-86964434156857) false = box27785_9_gram22_left := by decide +kernel

def box27785_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram22_run0 0 0 4 8 (-86964434156857) true).map Grid.toRows)
def box27785_9_gram22_right : Option (Grid 12) := box27785_9_gram22_rightRows.map Grid.ofRows
theorem box27785_9_gram22_right_eq : splitChild? row27785Orientation.signs box27785_9_gram22_run0 0 0 4 8 (-86964434156857) true = box27785_9_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
