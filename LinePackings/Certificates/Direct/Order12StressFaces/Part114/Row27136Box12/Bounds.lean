module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27136_12_start : Option (Grid 12) := box27136_12_startRows.map Grid.ofRows
theorem box27136_12_start_eq : (some (angleStart row27136Pattern row27136Cuts (208221114021707, 208590549928640))) = box27136_12_start := by decide +kernel

def box27136_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_start.bind (run row27136Orientation.signs 12 0x21303210927676922130321092764297719454a3a0439041))).map Grid.toRows)
def box27136_12_gram0_run0 : Option (Grid 12) := box27136_12_gram0_run0Rows.map Grid.ofRows
theorem box27136_12_gram0_run0_eq : (box27136_12_start.bind (run row27136Orientation.signs 12 0x21303210927676922130321092764297719454a3a0439041)) = box27136_12_gram0_run0 := by decide +kernel

theorem box27136_12_gram0_run : box27136_12_start.bind (run row27136Orientation.signs 12 0x21303210927676922130321092764297719454a3a0439041) = box27136_12_gram0_run0 :=
  box27136_12_gram0_run0_eq

def box27136_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_run0 0 0 3 7 (119621583717204) false).map Grid.toRows)
def box27136_12_gram0_left : Option (Grid 12) := box27136_12_gram0_leftRows.map Grid.ofRows
theorem box27136_12_gram0_left_eq : splitChild? row27136Orientation.signs box27136_12_gram0_run0 0 0 3 7 (119621583717204) false = box27136_12_gram0_left := by decide +kernel

def box27136_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_run0 0 0 3 7 (119621583717204) true).map Grid.toRows)
def box27136_12_gram0_right : Option (Grid 12) := box27136_12_gram0_rightRows.map Grid.ofRows
theorem box27136_12_gram0_right_eq : splitChild? row27136Orientation.signs box27136_12_gram0_run0 0 0 3 7 (119621583717204) true = box27136_12_gram0_right := by decide +kernel

theorem box27136_12_gram32_run : box27136_12_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram0_right

def box27136_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_right 0 0 4 7 (-82609122734400) false).map Grid.toRows)
def box27136_12_gram32_left : Option (Grid 12) := box27136_12_gram32_leftRows.map Grid.ofRows
theorem box27136_12_gram32_left_eq : splitChild? row27136Orientation.signs box27136_12_gram0_right 0 0 4 7 (-82609122734400) false = box27136_12_gram32_left := by decide +kernel

def box27136_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram0_right 0 0 4 7 (-82609122734400) true).map Grid.toRows)
def box27136_12_gram32_right : Option (Grid 12) := box27136_12_gram32_rightRows.map Grid.ofRows
theorem box27136_12_gram32_right_eq : splitChild? row27136Orientation.signs box27136_12_gram0_right 0 0 4 7 (-82609122734400) true = box27136_12_gram32_right := by decide +kernel

theorem box27136_12_gram34_run : box27136_12_gram32_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram32_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram32_right

def box27136_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram32_right 0 0 3 7 (164106066822922) false).map Grid.toRows)
def box27136_12_gram34_left : Option (Grid 12) := box27136_12_gram34_leftRows.map Grid.ofRows
theorem box27136_12_gram34_left_eq : splitChild? row27136Orientation.signs box27136_12_gram32_right 0 0 3 7 (164106066822922) false = box27136_12_gram34_left := by decide +kernel

def box27136_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram32_right 0 0 3 7 (164106066822922) true).map Grid.toRows)
def box27136_12_gram34_right : Option (Grid 12) := box27136_12_gram34_rightRows.map Grid.ofRows
theorem box27136_12_gram34_right_eq : splitChild? row27136Orientation.signs box27136_12_gram32_right 0 0 3 7 (164106066822922) true = box27136_12_gram34_right := by decide +kernel

theorem box27136_12_gram35_run : box27136_12_gram34_left.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram34_left :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram34_left

def box27136_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram34_left 0 0 4 7 (-54598642109429) false).map Grid.toRows)
def box27136_12_gram35_left : Option (Grid 12) := box27136_12_gram35_leftRows.map Grid.ofRows
theorem box27136_12_gram35_left_eq : splitChild? row27136Orientation.signs box27136_12_gram34_left 0 0 4 7 (-54598642109429) false = box27136_12_gram35_left := by decide +kernel

def box27136_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram34_left 0 0 4 7 (-54598642109429) true).map Grid.toRows)
def box27136_12_gram35_right : Option (Grid 12) := box27136_12_gram35_rightRows.map Grid.ofRows
theorem box27136_12_gram35_right_eq : splitChild? row27136Orientation.signs box27136_12_gram34_left 0 0 4 7 (-54598642109429) true = box27136_12_gram35_right := by decide +kernel

def box27136_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_12_gram35_left.bind (run row27136Orientation.signs 2 0x64977194))).map Grid.toRows)
def box27136_12_gram36_run0 : Option (Grid 12) := box27136_12_gram36_run0Rows.map Grid.ofRows
theorem box27136_12_gram36_run0_eq : (box27136_12_gram35_left.bind (run row27136Orientation.signs 2 0x64977194)) = box27136_12_gram36_run0 := by decide +kernel

theorem box27136_12_gram36_run : box27136_12_gram35_left.bind (run row27136Orientation.signs 2 0x64977194) = box27136_12_gram36_run0 :=
  box27136_12_gram36_run0_eq

def box27136_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram36_run0 0 0 3 7 (141863825270063) false).map Grid.toRows)
def box27136_12_gram36_left : Option (Grid 12) := box27136_12_gram36_leftRows.map Grid.ofRows
theorem box27136_12_gram36_left_eq : splitChild? row27136Orientation.signs box27136_12_gram36_run0 0 0 3 7 (141863825270063) false = box27136_12_gram36_left := by decide +kernel

def box27136_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram36_run0 0 0 3 7 (141863825270063) true).map Grid.toRows)
def box27136_12_gram36_right : Option (Grid 12) := box27136_12_gram36_rightRows.map Grid.ofRows
theorem box27136_12_gram36_right_eq : splitChild? row27136Orientation.signs box27136_12_gram36_run0 0 0 3 7 (141863825270063) true = box27136_12_gram36_right := by decide +kernel

theorem box27136_12_gram69_run : box27136_12_gram35_right.bind (run row27136Orientation.signs 0 0x0) = box27136_12_gram35_right :=
  run_from_zero row27136Orientation.signs 0 box27136_12_gram35_right

def box27136_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram35_right 0 0 3 7 (141863825270063) false).map Grid.toRows)
def box27136_12_gram69_left : Option (Grid 12) := box27136_12_gram69_leftRows.map Grid.ofRows
theorem box27136_12_gram69_left_eq : splitChild? row27136Orientation.signs box27136_12_gram35_right 0 0 3 7 (141863825270063) false = box27136_12_gram69_left := by decide +kernel

def box27136_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_12_gram35_right 0 0 3 7 (141863825270063) true).map Grid.toRows)
def box27136_12_gram69_right : Option (Grid 12) := box27136_12_gram69_rightRows.map Grid.ofRows
theorem box27136_12_gram69_right_eq : splitChild? row27136Orientation.signs box27136_12_gram35_right 0 0 3 7 (141863825270063) true = box27136_12_gram69_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
