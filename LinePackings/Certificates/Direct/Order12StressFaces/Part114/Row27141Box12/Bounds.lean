module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27141_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27141_12_start : Option (Grid 12) := box27141_12_startRows.map Grid.ofRows
theorem box27141_12_start_eq : (some (angleStart row27141Pattern row27141Cuts (208221114021707, 208590549928640))) = box27141_12_start := by decide +kernel

def box27141_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_start.bind (run row27141Orientation.signs 10 0x321074a642a663a4a04376a298b1b04190412130))).map Grid.toRows)
def box27141_12_gram0_run0 : Option (Grid 12) := box27141_12_gram0_run0Rows.map Grid.ofRows
theorem box27141_12_gram0_run0_eq : (box27141_12_start.bind (run row27141Orientation.signs 10 0x321074a642a663a4a04376a298b1b04190412130)) = box27141_12_gram0_run0 := by decide +kernel

theorem box27141_12_gram0_run : box27141_12_start.bind (run row27141Orientation.signs 10 0x321074a642a663a4a04376a298b1b04190412130) = box27141_12_gram0_run0 :=
  box27141_12_gram0_run0_eq

def box27141_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram0_run0 0 0 1 6 (119621583717204) false).map Grid.toRows)
def box27141_12_gram0_left : Option (Grid 12) := box27141_12_gram0_leftRows.map Grid.ofRows
theorem box27141_12_gram0_left_eq : splitChild? row27141Orientation.signs box27141_12_gram0_run0 0 0 1 6 (119621583717204) false = box27141_12_gram0_left := by decide +kernel

def box27141_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram0_run0 0 0 1 6 (119621583717204) true).map Grid.toRows)
def box27141_12_gram0_right : Option (Grid 12) := box27141_12_gram0_rightRows.map Grid.ofRows
theorem box27141_12_gram0_right_eq : splitChild? row27141Orientation.signs box27141_12_gram0_run0 0 0 1 6 (119621583717204) true = box27141_12_gram0_right := by decide +kernel

def box27141_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
def box27141_12_gram24_run0 : Option (Grid 12) := box27141_12_gram24_run0Rows.map Grid.ofRows
theorem box27141_12_gram24_run0_eq : (box27141_12_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_12_gram24_run0 := by decide +kernel

theorem box27141_12_gram24_run : box27141_12_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_12_gram24_run0 :=
  box27141_12_gram24_run0_eq

def box27141_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram24_run0 0 0 4 6 (-81116105753086) false).map Grid.toRows)
def box27141_12_gram24_left : Option (Grid 12) := box27141_12_gram24_leftRows.map Grid.ofRows
theorem box27141_12_gram24_left_eq : splitChild? row27141Orientation.signs box27141_12_gram24_run0 0 0 4 6 (-81116105753086) false = box27141_12_gram24_left := by decide +kernel

def box27141_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram24_run0 0 0 4 6 (-81116105753086) true).map Grid.toRows)
def box27141_12_gram24_right : Option (Grid 12) := box27141_12_gram24_rightRows.map Grid.ofRows
theorem box27141_12_gram24_right_eq : splitChild? row27141Orientation.signs box27141_12_gram24_run0 0 0 4 6 (-81116105753086) true = box27141_12_gram24_right := by decide +kernel

theorem box27141_12_gram26_run : box27141_12_gram24_right.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram24_right :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram24_right

def box27141_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram24_right 0 0 1 6 (164106066822922) false).map Grid.toRows)
def box27141_12_gram26_left : Option (Grid 12) := box27141_12_gram26_leftRows.map Grid.ofRows
theorem box27141_12_gram26_left_eq : splitChild? row27141Orientation.signs box27141_12_gram24_right 0 0 1 6 (164106066822922) false = box27141_12_gram26_left := by decide +kernel

def box27141_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram24_right 0 0 1 6 (164106066822922) true).map Grid.toRows)
def box27141_12_gram26_right : Option (Grid 12) := box27141_12_gram26_rightRows.map Grid.ofRows
theorem box27141_12_gram26_right_eq : splitChild? row27141Orientation.signs box27141_12_gram24_right 0 0 1 6 (164106066822922) true = box27141_12_gram26_right := by decide +kernel

def box27141_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram26_left.bind (run row27141Orientation.signs 3 0x86b998b1b165))).map Grid.toRows)
def box27141_12_gram27_run0 : Option (Grid 12) := box27141_12_gram27_run0Rows.map Grid.ofRows
theorem box27141_12_gram27_run0_eq : (box27141_12_gram26_left.bind (run row27141Orientation.signs 3 0x86b998b1b165)) = box27141_12_gram27_run0 := by decide +kernel

theorem box27141_12_gram27_run : box27141_12_gram26_left.bind (run row27141Orientation.signs 3 0x86b998b1b165) = box27141_12_gram27_run0 :=
  box27141_12_gram27_run0_eq

def box27141_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram27_run0 0 0 4 6 (-53852133618772) false).map Grid.toRows)
def box27141_12_gram27_left : Option (Grid 12) := box27141_12_gram27_leftRows.map Grid.ofRows
theorem box27141_12_gram27_left_eq : splitChild? row27141Orientation.signs box27141_12_gram27_run0 0 0 4 6 (-53852133618772) false = box27141_12_gram27_left := by decide +kernel

def box27141_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram27_run0 0 0 4 6 (-53852133618772) true).map Grid.toRows)
def box27141_12_gram27_right : Option (Grid 12) := box27141_12_gram27_rightRows.map Grid.ofRows
theorem box27141_12_gram27_right_eq : splitChild? row27141Orientation.signs box27141_12_gram27_run0 0 0 4 6 (-53852133618772) true = box27141_12_gram27_right := by decide +kernel

theorem box27141_12_gram49_run : box27141_12_gram27_right.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram27_right :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram27_right

def box27141_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram27_right 0 0 1 6 (141863825270063) false).map Grid.toRows)
def box27141_12_gram49_left : Option (Grid 12) := box27141_12_gram49_leftRows.map Grid.ofRows
theorem box27141_12_gram49_left_eq : splitChild? row27141Orientation.signs box27141_12_gram27_right 0 0 1 6 (141863825270063) false = box27141_12_gram49_left := by decide +kernel

def box27141_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram27_right 0 0 1 6 (141863825270063) true).map Grid.toRows)
def box27141_12_gram49_right : Option (Grid 12) := box27141_12_gram49_rightRows.map Grid.ofRows
theorem box27141_12_gram49_right_eq : splitChild? row27141Orientation.signs box27141_12_gram27_right 0 0 1 6 (141863825270063) true = box27141_12_gram49_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
