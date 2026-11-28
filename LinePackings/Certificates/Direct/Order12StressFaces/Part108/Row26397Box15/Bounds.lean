module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26397_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box26397_15_start : Option (Grid 12) := box26397_15_startRows.map Grid.ofRows
theorem box26397_15_start_eq : (some (angleStart row26397Pattern row26397Cuts (209329421742506, 209698857649439))) = box26397_15_start := by decide +kernel

def box26397_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_start.bind (run row26397Orientation.signs 12 0xb165216075a971b895a3a793a043904386b1b2615261b061))).map Grid.toRows)
def box26397_15_gram0_run0 : Option (Grid 12) := box26397_15_gram0_run0Rows.map Grid.ofRows
theorem box26397_15_gram0_run0_eq : (box26397_15_start.bind (run row26397Orientation.signs 12 0xb165216075a971b895a3a793a043904386b1b2615261b061)) = box26397_15_gram0_run0 := by decide +kernel

theorem box26397_15_gram0_run : box26397_15_start.bind (run row26397Orientation.signs 12 0xb165216075a971b895a3a793a043904386b1b2615261b061) = box26397_15_gram0_run0 :=
  box26397_15_gram0_run0_eq

def box26397_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram0_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
def box26397_15_gram0_left : Option (Grid 12) := box26397_15_gram0_leftRows.map Grid.ofRows
theorem box26397_15_gram0_left_eq : splitChild? row26397Orientation.signs box26397_15_gram0_run0 0 0 4 7 (-119787614801521) false = box26397_15_gram0_left := by decide +kernel

def box26397_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram0_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
def box26397_15_gram0_right : Option (Grid 12) := box26397_15_gram0_rightRows.map Grid.ofRows
theorem box26397_15_gram0_right_eq : splitChild? row26397Orientation.signs box26397_15_gram0_run0 0 0 4 7 (-119787614801521) true = box26397_15_gram0_right := by decide +kernel

theorem box26397_15_gram24_run : box26397_15_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram0_right

def box26397_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram0_right 0 0 2 4 (-104913141760135) false).map Grid.toRows)
def box26397_15_gram24_left : Option (Grid 12) := box26397_15_gram24_leftRows.map Grid.ofRows
theorem box26397_15_gram24_left_eq : splitChild? row26397Orientation.signs box26397_15_gram0_right 0 0 2 4 (-104913141760135) false = box26397_15_gram24_left := by decide +kernel

def box26397_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram0_right 0 0 2 4 (-104913141760135) true).map Grid.toRows)
def box26397_15_gram24_right : Option (Grid 12) := box26397_15_gram24_rightRows.map Grid.ofRows
theorem box26397_15_gram24_right_eq : splitChild? row26397Orientation.signs box26397_15_gram0_right 0 0 2 4 (-104913141760135) true = box26397_15_gram24_right := by decide +kernel

def box26397_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram24_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26397_15_gram25_run0 : Option (Grid 12) := box26397_15_gram25_run0Rows.map Grid.ofRows
theorem box26397_15_gram25_run0_eq : (box26397_15_gram24_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_15_gram25_run0 := by decide +kernel

theorem box26397_15_gram25_run : box26397_15_gram24_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_15_gram25_run0 :=
  box26397_15_gram25_run0_eq

def box26397_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram25_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
def box26397_15_gram25_left : Option (Grid 12) := box26397_15_gram25_leftRows.map Grid.ofRows
theorem box26397_15_gram25_left_eq : splitChild? row26397Orientation.signs box26397_15_gram25_run0 0 0 4 7 (-74831993377562) false = box26397_15_gram25_left := by decide +kernel

def box26397_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram25_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
def box26397_15_gram25_right : Option (Grid 12) := box26397_15_gram25_rightRows.map Grid.ofRows
theorem box26397_15_gram25_right_eq : splitChild? row26397Orientation.signs box26397_15_gram25_run0 0 0 4 7 (-74831993377562) true = box26397_15_gram25_right := by decide +kernel

def box26397_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram25_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
def box26397_15_gram26_run0 : Option (Grid 12) := box26397_15_gram26_run0Rows.map Grid.ofRows
theorem box26397_15_gram26_run0_eq : (box26397_15_gram25_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_15_gram26_run0 := by decide +kernel

theorem box26397_15_gram26_run : box26397_15_gram25_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_15_gram26_run0 :=
  box26397_15_gram26_run0_eq

def box26397_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram26_run0 0 0 2 4 (-135111597104455) false).map Grid.toRows)
def box26397_15_gram26_left : Option (Grid 12) := box26397_15_gram26_leftRows.map Grid.ofRows
theorem box26397_15_gram26_left_eq : splitChild? row26397Orientation.signs box26397_15_gram26_run0 0 0 2 4 (-135111597104455) false = box26397_15_gram26_left := by decide +kernel

def box26397_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram26_run0 0 0 2 4 (-135111597104455) true).map Grid.toRows)
def box26397_15_gram26_right : Option (Grid 12) := box26397_15_gram26_rightRows.map Grid.ofRows
theorem box26397_15_gram26_right_eq : splitChild? row26397Orientation.signs box26397_15_gram26_run0 0 0 2 4 (-135111597104455) true = box26397_15_gram26_right := by decide +kernel

theorem box26397_15_gram28_run : box26397_15_gram26_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram26_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram26_right

def box26397_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram26_right 0 0 4 7 (-97309804089542) false).map Grid.toRows)
def box26397_15_gram28_left : Option (Grid 12) := box26397_15_gram28_leftRows.map Grid.ofRows
theorem box26397_15_gram28_left_eq : splitChild? row26397Orientation.signs box26397_15_gram26_right 0 0 4 7 (-97309804089542) false = box26397_15_gram28_left := by decide +kernel

def box26397_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram26_right 0 0 4 7 (-97309804089542) true).map Grid.toRows)
def box26397_15_gram28_right : Option (Grid 12) := box26397_15_gram28_rightRows.map Grid.ofRows
theorem box26397_15_gram28_right_eq : splitChild? row26397Orientation.signs box26397_15_gram26_right 0 0 4 7 (-97309804089542) true = box26397_15_gram28_right := by decide +kernel

theorem box26397_15_gram61_run : box26397_15_gram25_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram25_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram25_right

def box26397_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram25_right 0 0 2 4 (-135111597104455) false).map Grid.toRows)
def box26397_15_gram61_left : Option (Grid 12) := box26397_15_gram61_leftRows.map Grid.ofRows
theorem box26397_15_gram61_left_eq : splitChild? row26397Orientation.signs box26397_15_gram25_right 0 0 2 4 (-135111597104455) false = box26397_15_gram61_left := by decide +kernel

def box26397_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram25_right 0 0 2 4 (-135111597104455) true).map Grid.toRows)
def box26397_15_gram61_right : Option (Grid 12) := box26397_15_gram61_rightRows.map Grid.ofRows
theorem box26397_15_gram61_right_eq : splitChild? row26397Orientation.signs box26397_15_gram25_right 0 0 2 4 (-135111597104455) true = box26397_15_gram61_right := by decide +kernel

theorem box26397_15_gram63_run : box26397_15_gram61_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram61_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram61_right

def box26397_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram61_right 0 0 4 7 (-52354182665582) false).map Grid.toRows)
def box26397_15_gram63_left : Option (Grid 12) := box26397_15_gram63_leftRows.map Grid.ofRows
theorem box26397_15_gram63_left_eq : splitChild? row26397Orientation.signs box26397_15_gram61_right 0 0 4 7 (-52354182665582) false = box26397_15_gram63_left := by decide +kernel

def box26397_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram61_right 0 0 4 7 (-52354182665582) true).map Grid.toRows)
def box26397_15_gram63_right : Option (Grid 12) := box26397_15_gram63_rightRows.map Grid.ofRows
theorem box26397_15_gram63_right_eq : splitChild? row26397Orientation.signs box26397_15_gram61_right 0 0 4 7 (-52354182665582) true = box26397_15_gram63_right := by decide +kernel

theorem box26397_15_gram114_run : box26397_15_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram24_right

def box26397_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram24_right 0 0 4 7 (-74831993377562) false).map Grid.toRows)
def box26397_15_gram114_left : Option (Grid 12) := box26397_15_gram114_leftRows.map Grid.ofRows
theorem box26397_15_gram114_left_eq : splitChild? row26397Orientation.signs box26397_15_gram24_right 0 0 4 7 (-74831993377562) false = box26397_15_gram114_left := by decide +kernel

def box26397_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram24_right 0 0 4 7 (-74831993377562) true).map Grid.toRows)
def box26397_15_gram114_right : Option (Grid 12) := box26397_15_gram114_rightRows.map Grid.ofRows
theorem box26397_15_gram114_right_eq : splitChild? row26397Orientation.signs box26397_15_gram24_right 0 0 4 7 (-74831993377562) true = box26397_15_gram114_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
