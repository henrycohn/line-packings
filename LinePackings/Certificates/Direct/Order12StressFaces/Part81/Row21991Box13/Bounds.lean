module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21991 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21991_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21991Pattern row21991Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21991_13_start : Option (Grid 12) := box21991_13_startRows.map Grid.ofRows
theorem box21991_13_start_eq : (some (angleStart row21991Pattern row21991Cuts (208959985835573, 209329421742506))) = box21991_13_start := by decide +kernel

def box21991_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_start.bind (run row21991Orientation.signs 14 0x8051502121303210738571852130321097bab3a9a5b785b7a5872185))).map Grid.toRows)
def box21991_13_gram0_run0 : Option (Grid 12) := box21991_13_gram0_run0Rows.map Grid.ofRows
theorem box21991_13_gram0_run0_eq : (box21991_13_start.bind (run row21991Orientation.signs 14 0x8051502121303210738571852130321097bab3a9a5b785b7a5872185)) = box21991_13_gram0_run0 := by decide +kernel

theorem box21991_13_gram0_run : box21991_13_start.bind (run row21991Orientation.signs 14 0x8051502121303210738571852130321097bab3a9a5b785b7a5872185) = box21991_13_gram0_run0 :=
  box21991_13_gram0_run0_eq

def box21991_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram0_run0 0 0 0 7 (136304335029521) false).map Grid.toRows)
def box21991_13_gram0_left : Option (Grid 12) := box21991_13_gram0_leftRows.map Grid.ofRows
theorem box21991_13_gram0_left_eq : splitChild? row21991Orientation.signs box21991_13_gram0_run0 0 0 0 7 (136304335029521) false = box21991_13_gram0_left := by decide +kernel

def box21991_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram0_run0 0 0 0 7 (136304335029521) true).map Grid.toRows)
def box21991_13_gram0_right : Option (Grid 12) := box21991_13_gram0_rightRows.map Grid.ofRows
theorem box21991_13_gram0_right_eq : splitChild? row21991Orientation.signs box21991_13_gram0_run0 0 0 0 7 (136304335029521) true = box21991_13_gram0_right := by decide +kernel

def box21991_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram0_right.bind (run row21991Orientation.signs 1 0xa253))).map Grid.toRows)
def box21991_13_gram4_run0 : Option (Grid 12) := box21991_13_gram4_run0Rows.map Grid.ofRows
theorem box21991_13_gram4_run0_eq : (box21991_13_gram0_right.bind (run row21991Orientation.signs 1 0xa253)) = box21991_13_gram4_run0 := by decide +kernel

theorem box21991_13_gram4_run : box21991_13_gram0_right.bind (run row21991Orientation.signs 1 0xa253) = box21991_13_gram4_run0 :=
  box21991_13_gram4_run0_eq

def box21991_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram4_run0 0 0 0 8 (147710261271363) false).map Grid.toRows)
def box21991_13_gram4_left : Option (Grid 12) := box21991_13_gram4_leftRows.map Grid.ofRows
theorem box21991_13_gram4_left_eq : splitChild? row21991Orientation.signs box21991_13_gram4_run0 0 0 0 8 (147710261271363) false = box21991_13_gram4_left := by decide +kernel

def box21991_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram4_run0 0 0 0 8 (147710261271363) true).map Grid.toRows)
def box21991_13_gram4_right : Option (Grid 12) := box21991_13_gram4_rightRows.map Grid.ofRows
theorem box21991_13_gram4_right_eq : splitChild? row21991Orientation.signs box21991_13_gram4_run0 0 0 0 8 (147710261271363) true = box21991_13_gram4_right := by decide +kernel

theorem box21991_13_gram18_run : box21991_13_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_13_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_13_gram4_right

def box21991_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram4_right 0 0 0 7 (172816878386013) false).map Grid.toRows)
def box21991_13_gram18_left : Option (Grid 12) := box21991_13_gram18_leftRows.map Grid.ofRows
theorem box21991_13_gram18_left_eq : splitChild? row21991Orientation.signs box21991_13_gram4_right 0 0 0 7 (172816878386013) false = box21991_13_gram18_left := by decide +kernel

def box21991_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram4_right 0 0 0 7 (172816878386013) true).map Grid.toRows)
def box21991_13_gram18_right : Option (Grid 12) := box21991_13_gram18_rightRows.map Grid.ofRows
theorem box21991_13_gram18_right_eq : splitChild? row21991Orientation.signs box21991_13_gram4_right 0 0 0 7 (172816878386013) true = box21991_13_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
