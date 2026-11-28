module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206189216533576, 206373934487043)))).map Grid.toRows)
def box27686_13_start : Option (Grid 12) := box27686_13_startRows.map Grid.ofRows
theorem box27686_13_start_eq : (some (angleStart row27686Pattern row27686Cuts (206189216533576, 206373934487043))) = box27686_13_start := by decide +kernel

def box27686_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_start.bind (run row27686Orientation.signs 5 0x32102130321043909140))).map Grid.toRows)
def box27686_13_gram0_run0 : Option (Grid 12) := box27686_13_gram0_run0Rows.map Grid.ofRows
theorem box27686_13_gram0_run0_eq : (box27686_13_start.bind (run row27686Orientation.signs 5 0x32102130321043909140)) = box27686_13_gram0_run0 := by decide +kernel

theorem box27686_13_gram0_run : box27686_13_start.bind (run row27686Orientation.signs 5 0x32102130321043909140) = box27686_13_gram0_run0 :=
  box27686_13_gram0_run0_eq

def box27686_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_run0 0 0 3 7 (14696021708163) false).map Grid.toRows)
def box27686_13_gram0_left : Option (Grid 12) := box27686_13_gram0_leftRows.map Grid.ofRows
theorem box27686_13_gram0_left_eq : splitChild? row27686Orientation.signs box27686_13_gram0_run0 0 0 3 7 (14696021708163) false = box27686_13_gram0_left := by decide +kernel

def box27686_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_run0 0 0 3 7 (14696021708163) true).map Grid.toRows)
def box27686_13_gram0_right : Option (Grid 12) := box27686_13_gram0_rightRows.map Grid.ofRows
theorem box27686_13_gram0_right_eq : splitChild? row27686Orientation.signs box27686_13_gram0_run0 0 0 3 7 (14696021708163) true = box27686_13_gram0_right := by decide +kernel

theorem box27686_13_gram1_run : box27686_13_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram0_left

def box27686_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_left 0 0 3 7 (-81142934681277) false).map Grid.toRows)
def box27686_13_gram1_left : Option (Grid 12) := box27686_13_gram1_leftRows.map Grid.ofRows
theorem box27686_13_gram1_left_eq : splitChild? row27686Orientation.signs box27686_13_gram0_left 0 0 3 7 (-81142934681277) false = box27686_13_gram1_left := by decide +kernel

def box27686_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_left 0 0 3 7 (-81142934681277) true).map Grid.toRows)
def box27686_13_gram1_right : Option (Grid 12) := box27686_13_gram1_rightRows.map Grid.ofRows
theorem box27686_13_gram1_right_eq : splitChild? row27686Orientation.signs box27686_13_gram0_left 0 0 3 7 (-81142934681277) true = box27686_13_gram1_right := by decide +kernel

theorem box27686_13_gram23_run : box27686_13_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1_right

def box27686_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1_right 0 0 1 7 (-113489523412053) false).map Grid.toRows)
def box27686_13_gram23_left : Option (Grid 12) := box27686_13_gram23_leftRows.map Grid.ofRows
theorem box27686_13_gram23_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1_right 0 0 1 7 (-113489523412053) false = box27686_13_gram23_left := by decide +kernel

def box27686_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1_right 0 0 1 7 (-113489523412053) true).map Grid.toRows)
def box27686_13_gram23_right : Option (Grid 12) := box27686_13_gram23_rightRows.map Grid.ofRows
theorem box27686_13_gram23_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1_right 0 0 1 7 (-113489523412053) true = box27686_13_gram23_right := by decide +kernel

def box27686_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram23_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_13_gram24_run0 : Option (Grid 12) := box27686_13_gram24_run0Rows.map Grid.ofRows
theorem box27686_13_gram24_run0_eq : (box27686_13_gram23_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_13_gram24_run0 := by decide +kernel

theorem box27686_13_gram24_run : box27686_13_gram23_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_13_gram24_run0 :=
  box27686_13_gram24_run0_eq

def box27686_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_run0 0 0 1 10 (113489523412052) false).map Grid.toRows)
def box27686_13_gram24_left : Option (Grid 12) := box27686_13_gram24_leftRows.map Grid.ofRows
theorem box27686_13_gram24_left_eq : splitChild? row27686Orientation.signs box27686_13_gram24_run0 0 0 1 10 (113489523412052) false = box27686_13_gram24_left := by decide +kernel

def box27686_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_run0 0 0 1 10 (113489523412052) true).map Grid.toRows)
def box27686_13_gram24_right : Option (Grid 12) := box27686_13_gram24_rightRows.map Grid.ofRows
theorem box27686_13_gram24_right_eq : splitChild? row27686Orientation.signs box27686_13_gram24_run0 0 0 1 10 (113489523412052) true = box27686_13_gram24_right := by decide +kernel

theorem box27686_13_gram92_run : box27686_13_gram24_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram24_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram24_right

def box27686_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_right 0 0 3 7 (-33223456486557) false).map Grid.toRows)
def box27686_13_gram92_left : Option (Grid 12) := box27686_13_gram92_leftRows.map Grid.ofRows
theorem box27686_13_gram92_left_eq : splitChild? row27686Orientation.signs box27686_13_gram24_right 0 0 3 7 (-33223456486557) false = box27686_13_gram92_left := by decide +kernel

def box27686_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_right 0 0 3 7 (-33223456486557) true).map Grid.toRows)
def box27686_13_gram92_right : Option (Grid 12) := box27686_13_gram92_rightRows.map Grid.ofRows
theorem box27686_13_gram92_right_eq : splitChild? row27686Orientation.signs box27686_13_gram24_right 0 0 3 7 (-33223456486557) true = box27686_13_gram92_right := by decide +kernel

theorem box27686_13_gram114_run : box27686_13_gram92_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram92_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram92_right

def box27686_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram92_right 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram114_left : Option (Grid 12) := box27686_13_gram114_leftRows.map Grid.ofRows
theorem box27686_13_gram114_left_eq : splitChild? row27686Orientation.signs box27686_13_gram92_right 0 0 1 10 (159931728949547) false = box27686_13_gram114_left := by decide +kernel

def box27686_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram92_right 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram114_right : Option (Grid 12) := box27686_13_gram114_rightRows.map Grid.ofRows
theorem box27686_13_gram114_right_eq : splitChild? row27686Orientation.signs box27686_13_gram92_right 0 0 1 10 (159931728949547) true = box27686_13_gram114_right := by decide +kernel

theorem box27686_13_gram115_run : box27686_13_gram114_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram114_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram114_left

def box27686_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram114_left 0 0 1 7 (-159931728949548) false).map Grid.toRows)
def box27686_13_gram115_left : Option (Grid 12) := box27686_13_gram115_leftRows.map Grid.ofRows
theorem box27686_13_gram115_left_eq : splitChild? row27686Orientation.signs box27686_13_gram114_left 0 0 1 7 (-159931728949548) false = box27686_13_gram115_left := by decide +kernel

def box27686_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram114_left 0 0 1 7 (-159931728949548) true).map Grid.toRows)
def box27686_13_gram115_right : Option (Grid 12) := box27686_13_gram115_rightRows.map Grid.ofRows
theorem box27686_13_gram115_right_eq : splitChild? row27686Orientation.signs box27686_13_gram114_left 0 0 1 7 (-159931728949548) true = box27686_13_gram115_right := by decide +kernel

def box27686_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_13_gram127_run0 : Option (Grid 12) := box27686_13_gram127_run0Rows.map Grid.ofRows
theorem box27686_13_gram127_run0_eq : (box27686_13_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_13_gram127_run0 := by decide +kernel

theorem box27686_13_gram127_run : box27686_13_gram115_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_13_gram127_run0 :=
  box27686_13_gram127_run0_eq

def box27686_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
def box27686_13_gram127_left : Option (Grid 12) := box27686_13_gram127_leftRows.map Grid.ofRows
theorem box27686_13_gram127_left_eq : splitChild? row27686Orientation.signs box27686_13_gram127_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram127_left := by decide +kernel

def box27686_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
def box27686_13_gram127_right : Option (Grid 12) := box27686_13_gram127_rightRows.map Grid.ofRows
theorem box27686_13_gram127_right_eq : splitChild? row27686Orientation.signs box27686_13_gram127_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram127_right := by decide +kernel

theorem box27686_13_gram205_run : box27686_13_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram23_right

def box27686_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram23_right 0 0 1 10 (113489523412052) false).map Grid.toRows)
def box27686_13_gram205_left : Option (Grid 12) := box27686_13_gram205_leftRows.map Grid.ofRows
theorem box27686_13_gram205_left_eq : splitChild? row27686Orientation.signs box27686_13_gram23_right 0 0 1 10 (113489523412052) false = box27686_13_gram205_left := by decide +kernel

def box27686_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram23_right 0 0 1 10 (113489523412052) true).map Grid.toRows)
def box27686_13_gram205_right : Option (Grid 12) := box27686_13_gram205_rightRows.map Grid.ofRows
theorem box27686_13_gram205_right_eq : splitChild? row27686Orientation.signs box27686_13_gram23_right 0 0 1 10 (113489523412052) true = box27686_13_gram205_right := by decide +kernel

theorem box27686_13_gram206_run : box27686_13_gram205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram205_left

def box27686_13_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram205_left 0 0 3 7 (-33223456486557) false).map Grid.toRows)
def box27686_13_gram206_left : Option (Grid 12) := box27686_13_gram206_leftRows.map Grid.ofRows
theorem box27686_13_gram206_left_eq : splitChild? row27686Orientation.signs box27686_13_gram205_left 0 0 3 7 (-33223456486557) false = box27686_13_gram206_left := by decide +kernel

def box27686_13_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram205_left 0 0 3 7 (-33223456486557) true).map Grid.toRows)
def box27686_13_gram206_right : Option (Grid 12) := box27686_13_gram206_rightRows.map Grid.ofRows
theorem box27686_13_gram206_right_eq : splitChild? row27686Orientation.signs box27686_13_gram205_left 0 0 3 7 (-33223456486557) true = box27686_13_gram206_right := by decide +kernel

def box27686_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram206_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_13_gram230_run0 : Option (Grid 12) := box27686_13_gram230_run0Rows.map Grid.ofRows
theorem box27686_13_gram230_run0_eq : (box27686_13_gram206_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_13_gram230_run0 := by decide +kernel

theorem box27686_13_gram230_run : box27686_13_gram206_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_13_gram230_run0 :=
  box27686_13_gram230_run0_eq

def box27686_13_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram230_run0 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram230_left : Option (Grid 12) := box27686_13_gram230_leftRows.map Grid.ofRows
theorem box27686_13_gram230_left_eq : splitChild? row27686Orientation.signs box27686_13_gram230_run0 0 0 1 7 (-67047317874558) false = box27686_13_gram230_left := by decide +kernel

def box27686_13_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram230_run0 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram230_right : Option (Grid 12) := box27686_13_gram230_rightRows.map Grid.ofRows
theorem box27686_13_gram230_right_eq : splitChild? row27686Orientation.signs box27686_13_gram230_run0 0 0 1 7 (-67047317874558) true = box27686_13_gram230_right := by decide +kernel

theorem box27686_13_gram279_run : box27686_13_gram205_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram205_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram205_right

def box27686_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram205_right 0 0 3 7 (-33223456486557) false).map Grid.toRows)
def box27686_13_gram279_left : Option (Grid 12) := box27686_13_gram279_leftRows.map Grid.ofRows
theorem box27686_13_gram279_left_eq : splitChild? row27686Orientation.signs box27686_13_gram205_right 0 0 3 7 (-33223456486557) false = box27686_13_gram279_left := by decide +kernel

def box27686_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram205_right 0 0 3 7 (-33223456486557) true).map Grid.toRows)
def box27686_13_gram279_right : Option (Grid 12) := box27686_13_gram279_rightRows.map Grid.ofRows
theorem box27686_13_gram279_right_eq : splitChild? row27686Orientation.signs box27686_13_gram205_right 0 0 3 7 (-33223456486557) true = box27686_13_gram279_right := by decide +kernel

def box27686_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram279_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_13_gram293_run0 : Option (Grid 12) := box27686_13_gram293_run0Rows.map Grid.ofRows
theorem box27686_13_gram293_run0_eq : (box27686_13_gram279_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_13_gram293_run0 := by decide +kernel

theorem box27686_13_gram293_run : box27686_13_gram279_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_13_gram293_run0 :=
  box27686_13_gram293_run0_eq

def box27686_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram293_run0 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram293_left : Option (Grid 12) := box27686_13_gram293_leftRows.map Grid.ofRows
theorem box27686_13_gram293_left_eq : splitChild? row27686Orientation.signs box27686_13_gram293_run0 0 0 1 7 (-67047317874558) false = box27686_13_gram293_left := by decide +kernel

def box27686_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram293_run0 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram293_right : Option (Grid 12) := box27686_13_gram293_rightRows.map Grid.ofRows
theorem box27686_13_gram293_right_eq : splitChild? row27686Orientation.signs box27686_13_gram293_run0 0 0 1 7 (-67047317874558) true = box27686_13_gram293_right := by decide +kernel

theorem box27686_13_gram294_run : box27686_13_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram293_left

def box27686_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram293_left 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram294_left : Option (Grid 12) := box27686_13_gram294_leftRows.map Grid.ofRows
theorem box27686_13_gram294_left_eq : splitChild? row27686Orientation.signs box27686_13_gram293_left 0 0 1 10 (159931728949547) false = box27686_13_gram294_left := by decide +kernel

def box27686_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram293_left 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram294_right : Option (Grid 12) := box27686_13_gram294_rightRows.map Grid.ofRows
theorem box27686_13_gram294_right_eq : splitChild? row27686Orientation.signs box27686_13_gram293_left 0 0 1 10 (159931728949547) true = box27686_13_gram294_right := by decide +kernel

def box27686_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram294_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_13_gram295_run0 : Option (Grid 12) := box27686_13_gram295_run0Rows.map Grid.ofRows
theorem box27686_13_gram295_run0_eq : (box27686_13_gram294_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_13_gram295_run0 := by decide +kernel

theorem box27686_13_gram295_run : box27686_13_gram294_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_13_gram295_run0 :=
  box27686_13_gram295_run0_eq

def box27686_13_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram295_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
def box27686_13_gram295_left : Option (Grid 12) := box27686_13_gram295_leftRows.map Grid.ofRows
theorem box27686_13_gram295_left_eq : splitChild? row27686Orientation.signs box27686_13_gram295_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram295_left := by decide +kernel

def box27686_13_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram295_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
def box27686_13_gram295_right : Option (Grid 12) := box27686_13_gram295_rightRows.map Grid.ofRows
theorem box27686_13_gram295_right_eq : splitChild? row27686Orientation.signs box27686_13_gram295_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram295_right := by decide +kernel

def box27686_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram295_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_13_gram296_run0 : Option (Grid 12) := box27686_13_gram296_run0Rows.map Grid.ofRows
theorem box27686_13_gram296_run0_eq : (box27686_13_gram295_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_13_gram296_run0 := by decide +kernel

theorem box27686_13_gram296_run : box27686_13_gram295_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_13_gram296_run0 :=
  box27686_13_gram296_run0_eq

def box27686_13_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram296_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram296_left : Option (Grid 12) := box27686_13_gram296_leftRows.map Grid.ofRows
theorem box27686_13_gram296_left_eq : splitChild? row27686Orientation.signs box27686_13_gram296_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram296_left := by decide +kernel

def box27686_13_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram296_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram296_right : Option (Grid 12) := box27686_13_gram296_rightRows.map Grid.ofRows
theorem box27686_13_gram296_right_eq : splitChild? row27686Orientation.signs box27686_13_gram296_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram296_right := by decide +kernel

theorem box27686_13_gram339_run : box27686_13_gram295_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram295_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram295_right

def box27686_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram295_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram339_left : Option (Grid 12) := box27686_13_gram339_leftRows.map Grid.ofRows
theorem box27686_13_gram339_left_eq : splitChild? row27686Orientation.signs box27686_13_gram295_right 0 0 1 7 (-90268420643306) false = box27686_13_gram339_left := by decide +kernel

def box27686_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram295_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram339_right : Option (Grid 12) := box27686_13_gram339_rightRows.map Grid.ofRows
theorem box27686_13_gram339_right_eq : splitChild? row27686Orientation.signs box27686_13_gram295_right 0 0 1 7 (-90268420643306) true = box27686_13_gram339_right := by decide +kernel

def box27686_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram339_right.bind (run row27686Orientation.signs 6 0x954132704375a47154717031))).map Grid.toRows)
def box27686_13_gram369_run0 : Option (Grid 12) := box27686_13_gram369_run0Rows.map Grid.ofRows
theorem box27686_13_gram369_run0_eq : (box27686_13_gram339_right.bind (run row27686Orientation.signs 6 0x954132704375a47154717031)) = box27686_13_gram369_run0 := by decide +kernel

theorem box27686_13_gram369_run : box27686_13_gram339_right.bind (run row27686Orientation.signs 6 0x954132704375a47154717031) = box27686_13_gram369_run0 :=
  box27686_13_gram369_run0_eq

def box27686_13_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram369_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram369_left : Option (Grid 12) := box27686_13_gram369_leftRows.map Grid.ofRows
theorem box27686_13_gram369_left_eq : splitChild? row27686Orientation.signs box27686_13_gram369_run0 0 0 1 10 (136710626180799) false = box27686_13_gram369_left := by decide +kernel

def box27686_13_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram369_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram369_right : Option (Grid 12) := box27686_13_gram369_rightRows.map Grid.ofRows
theorem box27686_13_gram369_right_eq : splitChild? row27686Orientation.signs box27686_13_gram369_run0 0 0 1 10 (136710626180799) true = box27686_13_gram369_right := by decide +kernel

def box27686_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram294_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_13_gram400_run0 : Option (Grid 12) := box27686_13_gram400_run0Rows.map Grid.ofRows
theorem box27686_13_gram400_run0_eq : (box27686_13_gram294_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_13_gram400_run0 := by decide +kernel

theorem box27686_13_gram400_run : box27686_13_gram294_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_13_gram400_run0 :=
  box27686_13_gram400_run0_eq

def box27686_13_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram400_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
def box27686_13_gram400_left : Option (Grid 12) := box27686_13_gram400_leftRows.map Grid.ofRows
theorem box27686_13_gram400_left_eq : splitChild? row27686Orientation.signs box27686_13_gram400_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram400_left := by decide +kernel

def box27686_13_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram400_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
def box27686_13_gram400_right : Option (Grid 12) := box27686_13_gram400_rightRows.map Grid.ofRows
theorem box27686_13_gram400_right_eq : splitChild? row27686Orientation.signs box27686_13_gram400_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram400_right := by decide +kernel

def box27686_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram293_right.bind (run row27686Orientation.signs 6 0x213021733210217332707031))).map Grid.toRows)
def box27686_13_gram425_run0 : Option (Grid 12) := box27686_13_gram425_run0Rows.map Grid.ofRows
theorem box27686_13_gram425_run0_eq : (box27686_13_gram293_right.bind (run row27686Orientation.signs 6 0x213021733210217332707031)) = box27686_13_gram425_run0 := by decide +kernel

theorem box27686_13_gram425_run : box27686_13_gram293_right.bind (run row27686Orientation.signs 6 0x213021733210217332707031) = box27686_13_gram425_run0 :=
  box27686_13_gram425_run0_eq

def box27686_13_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram425_run0 0 0 1 10 (145707847043935) false).map Grid.toRows)
def box27686_13_gram425_left : Option (Grid 12) := box27686_13_gram425_leftRows.map Grid.ofRows
theorem box27686_13_gram425_left_eq : splitChild? row27686Orientation.signs box27686_13_gram425_run0 0 0 1 10 (145707847043935) false = box27686_13_gram425_left := by decide +kernel

def box27686_13_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram425_run0 0 0 1 10 (145707847043935) true).map Grid.toRows)
def box27686_13_gram425_right : Option (Grid 12) := box27686_13_gram425_rightRows.map Grid.ofRows
theorem box27686_13_gram425_right_eq : splitChild? row27686Orientation.signs box27686_13_gram425_run0 0 0 1 10 (145707847043935) true = box27686_13_gram425_right := by decide +kernel

theorem box27686_13_gram448_run : box27686_13_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram0_right

def box27686_13_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_right 0 0 3 7 (110534978097603) false).map Grid.toRows)
def box27686_13_gram448_left : Option (Grid 12) := box27686_13_gram448_leftRows.map Grid.ofRows
theorem box27686_13_gram448_left_eq : splitChild? row27686Orientation.signs box27686_13_gram0_right 0 0 3 7 (110534978097603) false = box27686_13_gram448_left := by decide +kernel

def box27686_13_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram0_right 0 0 3 7 (110534978097603) true).map Grid.toRows)
def box27686_13_gram448_right : Option (Grid 12) := box27686_13_gram448_rightRows.map Grid.ofRows
theorem box27686_13_gram448_right_eq : splitChild? row27686Orientation.signs box27686_13_gram0_right 0 0 3 7 (110534978097603) true = box27686_13_gram448_right := by decide +kernel

theorem box27686_13_gram449_run : box27686_13_gram448_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram448_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram448_left

def box27686_13_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram448_left 0 0 1 7 (-113489523412053) false).map Grid.toRows)
def box27686_13_gram449_left : Option (Grid 12) := box27686_13_gram449_leftRows.map Grid.ofRows
theorem box27686_13_gram449_left_eq : splitChild? row27686Orientation.signs box27686_13_gram448_left 0 0 1 7 (-113489523412053) false = box27686_13_gram449_left := by decide +kernel

def box27686_13_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram448_left 0 0 1 7 (-113489523412053) true).map Grid.toRows)
def box27686_13_gram449_right : Option (Grid 12) := box27686_13_gram449_rightRows.map Grid.ofRows
theorem box27686_13_gram449_right_eq : splitChild? row27686Orientation.signs box27686_13_gram448_left 0 0 1 7 (-113489523412053) true = box27686_13_gram449_right := by decide +kernel

def box27686_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram449_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_13_gram450_run0 : Option (Grid 12) := box27686_13_gram450_run0Rows.map Grid.ofRows
theorem box27686_13_gram450_run0_eq : (box27686_13_gram449_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_13_gram450_run0 := by decide +kernel

theorem box27686_13_gram450_run : box27686_13_gram449_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_13_gram450_run0 :=
  box27686_13_gram450_run0_eq

def box27686_13_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_run0 0 0 1 10 (113489523412052) false).map Grid.toRows)
def box27686_13_gram450_left : Option (Grid 12) := box27686_13_gram450_leftRows.map Grid.ofRows
theorem box27686_13_gram450_left_eq : splitChild? row27686Orientation.signs box27686_13_gram450_run0 0 0 1 10 (113489523412052) false = box27686_13_gram450_left := by decide +kernel

def box27686_13_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram450_run0 0 0 1 10 (113489523412052) true).map Grid.toRows)
def box27686_13_gram450_right : Option (Grid 12) := box27686_13_gram450_rightRows.map Grid.ofRows
theorem box27686_13_gram450_right_eq : splitChild? row27686Orientation.signs box27686_13_gram450_run0 0 0 1 10 (113489523412052) true = box27686_13_gram450_right := by decide +kernel

theorem box27686_13_gram531_run : box27686_13_gram449_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram449_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram449_right

def box27686_13_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram449_right 0 0 1 10 (113489523412052) false).map Grid.toRows)
def box27686_13_gram531_left : Option (Grid 12) := box27686_13_gram531_leftRows.map Grid.ofRows
theorem box27686_13_gram531_left_eq : splitChild? row27686Orientation.signs box27686_13_gram449_right 0 0 1 10 (113489523412052) false = box27686_13_gram531_left := by decide +kernel

def box27686_13_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram449_right 0 0 1 10 (113489523412052) true).map Grid.toRows)
def box27686_13_gram531_right : Option (Grid 12) := box27686_13_gram531_rightRows.map Grid.ofRows
theorem box27686_13_gram531_right_eq : splitChild? row27686Orientation.signs box27686_13_gram449_right 0 0 1 10 (113489523412052) true = box27686_13_gram531_right := by decide +kernel

theorem box27686_13_gram532_run : box27686_13_gram531_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram531_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram531_left

def box27686_13_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram531_left 0 0 3 7 (62615499902883) false).map Grid.toRows)
def box27686_13_gram532_left : Option (Grid 12) := box27686_13_gram532_leftRows.map Grid.ofRows
theorem box27686_13_gram532_left_eq : splitChild? row27686Orientation.signs box27686_13_gram531_left 0 0 3 7 (62615499902883) false = box27686_13_gram532_left := by decide +kernel

def box27686_13_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram531_left 0 0 3 7 (62615499902883) true).map Grid.toRows)
def box27686_13_gram532_right : Option (Grid 12) := box27686_13_gram532_rightRows.map Grid.ofRows
theorem box27686_13_gram532_right_eq : splitChild? row27686Orientation.signs box27686_13_gram531_left 0 0 3 7 (62615499902883) true = box27686_13_gram532_right := by decide +kernel

theorem box27686_13_gram533_run : box27686_13_gram532_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram532_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram532_left

def box27686_13_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram532_left 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram533_left : Option (Grid 12) := box27686_13_gram533_leftRows.map Grid.ofRows
theorem box27686_13_gram533_left_eq : splitChild? row27686Orientation.signs box27686_13_gram532_left 0 0 1 7 (-67047317874558) false = box27686_13_gram533_left := by decide +kernel

def box27686_13_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram532_left 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram533_right : Option (Grid 12) := box27686_13_gram533_rightRows.map Grid.ofRows
theorem box27686_13_gram533_right_eq : splitChild? row27686Orientation.signs box27686_13_gram532_left 0 0 1 7 (-67047317874558) true = box27686_13_gram533_right := by decide +kernel

theorem box27686_13_gram577_run : box27686_13_gram533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram533_right

def box27686_13_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram533_right 0 0 1 10 (67047317874557) false).map Grid.toRows)
def box27686_13_gram577_left : Option (Grid 12) := box27686_13_gram577_leftRows.map Grid.ofRows
theorem box27686_13_gram577_left_eq : splitChild? row27686Orientation.signs box27686_13_gram533_right 0 0 1 10 (67047317874557) false = box27686_13_gram577_left := by decide +kernel

def box27686_13_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram533_right 0 0 1 10 (67047317874557) true).map Grid.toRows)
def box27686_13_gram577_right : Option (Grid 12) := box27686_13_gram577_rightRows.map Grid.ofRows
theorem box27686_13_gram577_right_eq : splitChild? row27686Orientation.signs box27686_13_gram533_right 0 0 1 10 (67047317874557) true = box27686_13_gram577_right := by decide +kernel

theorem box27686_13_gram593_run : box27686_13_gram577_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram577_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram577_right

def box27686_13_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram577_right 0 0 3 7 (38655760805523) false).map Grid.toRows)
def box27686_13_gram593_left : Option (Grid 12) := box27686_13_gram593_leftRows.map Grid.ofRows
theorem box27686_13_gram593_left_eq : splitChild? row27686Orientation.signs box27686_13_gram577_right 0 0 3 7 (38655760805523) false = box27686_13_gram593_left := by decide +kernel

def box27686_13_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram577_right 0 0 3 7 (38655760805523) true).map Grid.toRows)
def box27686_13_gram593_right : Option (Grid 12) := box27686_13_gram593_rightRows.map Grid.ofRows
theorem box27686_13_gram593_right_eq : splitChild? row27686Orientation.signs box27686_13_gram577_right 0 0 3 7 (38655760805523) true = box27686_13_gram593_right := by decide +kernel

theorem box27686_13_gram628_run : box27686_13_gram532_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram532_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram532_right

def box27686_13_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram532_right 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram628_left : Option (Grid 12) := box27686_13_gram628_leftRows.map Grid.ofRows
theorem box27686_13_gram628_left_eq : splitChild? row27686Orientation.signs box27686_13_gram532_right 0 0 1 7 (-67047317874558) false = box27686_13_gram628_left := by decide +kernel

def box27686_13_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram532_right 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram628_right : Option (Grid 12) := box27686_13_gram628_rightRows.map Grid.ofRows
theorem box27686_13_gram628_right_eq : splitChild? row27686Orientation.signs box27686_13_gram532_right 0 0 1 7 (-67047317874558) true = box27686_13_gram628_right := by decide +kernel

theorem box27686_13_gram676_run : box27686_13_gram628_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram628_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram628_right

def box27686_13_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram628_right 0 0 1 10 (67047317874557) false).map Grid.toRows)
def box27686_13_gram676_left : Option (Grid 12) := box27686_13_gram676_leftRows.map Grid.ofRows
theorem box27686_13_gram676_left_eq : splitChild? row27686Orientation.signs box27686_13_gram628_right 0 0 1 10 (67047317874557) false = box27686_13_gram676_left := by decide +kernel

def box27686_13_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram628_right 0 0 1 10 (67047317874557) true).map Grid.toRows)
def box27686_13_gram676_right : Option (Grid 12) := box27686_13_gram676_rightRows.map Grid.ofRows
theorem box27686_13_gram676_right_eq : splitChild? row27686Orientation.signs box27686_13_gram628_right 0 0 1 10 (67047317874557) true = box27686_13_gram676_right := by decide +kernel

theorem box27686_13_gram677_run : box27686_13_gram676_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram676_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram676_left

def box27686_13_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram676_left 0 0 3 7 (86575239000243) false).map Grid.toRows)
def box27686_13_gram677_left : Option (Grid 12) := box27686_13_gram677_leftRows.map Grid.ofRows
theorem box27686_13_gram677_left_eq : splitChild? row27686Orientation.signs box27686_13_gram676_left 0 0 3 7 (86575239000243) false = box27686_13_gram677_left := by decide +kernel

def box27686_13_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram676_left 0 0 3 7 (86575239000243) true).map Grid.toRows)
def box27686_13_gram677_right : Option (Grid 12) := box27686_13_gram677_rightRows.map Grid.ofRows
theorem box27686_13_gram677_right_eq : splitChild? row27686Orientation.signs box27686_13_gram676_left 0 0 3 7 (86575239000243) true = box27686_13_gram677_right := by decide +kernel

theorem box27686_13_gram724_run : box27686_13_gram676_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram676_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram676_right

def box27686_13_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram676_right 0 0 3 7 (86575239000243) false).map Grid.toRows)
def box27686_13_gram724_left : Option (Grid 12) := box27686_13_gram724_leftRows.map Grid.ofRows
theorem box27686_13_gram724_left_eq : splitChild? row27686Orientation.signs box27686_13_gram676_right 0 0 3 7 (86575239000243) false = box27686_13_gram724_left := by decide +kernel

def box27686_13_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram676_right 0 0 3 7 (86575239000243) true).map Grid.toRows)
def box27686_13_gram724_right : Option (Grid 12) := box27686_13_gram724_rightRows.map Grid.ofRows
theorem box27686_13_gram724_right_eq : splitChild? row27686Orientation.signs box27686_13_gram676_right 0 0 3 7 (86575239000243) true = box27686_13_gram724_right := by decide +kernel

theorem box27686_13_gram725_run : box27686_13_gram724_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram724_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram724_left

def box27686_13_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram724_left 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram725_left : Option (Grid 12) := box27686_13_gram725_leftRows.map Grid.ofRows
theorem box27686_13_gram725_left_eq : splitChild? row27686Orientation.signs box27686_13_gram724_left 0 0 1 7 (-43826215105810) false = box27686_13_gram725_left := by decide +kernel

def box27686_13_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram724_left 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram725_right : Option (Grid 12) := box27686_13_gram725_rightRows.map Grid.ofRows
theorem box27686_13_gram725_right_eq : splitChild? row27686Orientation.signs box27686_13_gram724_left 0 0 1 7 (-43826215105810) true = box27686_13_gram725_right := by decide +kernel

def box27686_13_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram725_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_13_gram733_run0 : Option (Grid 12) := box27686_13_gram733_run0Rows.map Grid.ofRows
theorem box27686_13_gram733_run0_eq : (box27686_13_gram725_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram733_run0 := by decide +kernel

theorem box27686_13_gram733_run : box27686_13_gram725_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram733_run0 :=
  box27686_13_gram733_run0_eq

def box27686_13_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram733_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
def box27686_13_gram733_left : Option (Grid 12) := box27686_13_gram733_leftRows.map Grid.ofRows
theorem box27686_13_gram733_left_eq : splitChild? row27686Orientation.signs box27686_13_gram733_run0 0 0 1 10 (90268420643304) false = box27686_13_gram733_left := by decide +kernel

def box27686_13_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram733_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
def box27686_13_gram733_right : Option (Grid 12) := box27686_13_gram733_rightRows.map Grid.ofRows
theorem box27686_13_gram733_right_eq : splitChild? row27686Orientation.signs box27686_13_gram733_run0 0 0 1 10 (90268420643304) true = box27686_13_gram733_right := by decide +kernel

theorem box27686_13_gram758_run : box27686_13_gram724_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram724_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram724_right

def box27686_13_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram724_right 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram758_left : Option (Grid 12) := box27686_13_gram758_leftRows.map Grid.ofRows
theorem box27686_13_gram758_left_eq : splitChild? row27686Orientation.signs box27686_13_gram724_right 0 0 1 7 (-43826215105810) false = box27686_13_gram758_left := by decide +kernel

def box27686_13_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram724_right 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram758_right : Option (Grid 12) := box27686_13_gram758_rightRows.map Grid.ofRows
theorem box27686_13_gram758_right_eq : splitChild? row27686Orientation.signs box27686_13_gram724_right 0 0 1 7 (-43826215105810) true = box27686_13_gram758_right := by decide +kernel

theorem box27686_13_gram766_run : box27686_13_gram758_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram758_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram758_right

def box27686_13_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram758_right 0 0 1 10 (90268420643304) false).map Grid.toRows)
def box27686_13_gram766_left : Option (Grid 12) := box27686_13_gram766_leftRows.map Grid.ofRows
theorem box27686_13_gram766_left_eq : splitChild? row27686Orientation.signs box27686_13_gram758_right 0 0 1 10 (90268420643304) false = box27686_13_gram766_left := by decide +kernel

def box27686_13_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram758_right 0 0 1 10 (90268420643304) true).map Grid.toRows)
def box27686_13_gram766_right : Option (Grid 12) := box27686_13_gram766_rightRows.map Grid.ofRows
theorem box27686_13_gram766_right_eq : splitChild? row27686Orientation.signs box27686_13_gram758_right 0 0 1 10 (90268420643304) true = box27686_13_gram766_right := by decide +kernel

theorem box27686_13_gram767_run : box27686_13_gram766_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram766_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram766_left

def box27686_13_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram766_left 0 0 3 7 (98555108548923) false).map Grid.toRows)
def box27686_13_gram767_left : Option (Grid 12) := box27686_13_gram767_leftRows.map Grid.ofRows
theorem box27686_13_gram767_left_eq : splitChild? row27686Orientation.signs box27686_13_gram766_left 0 0 3 7 (98555108548923) false = box27686_13_gram767_left := by decide +kernel

def box27686_13_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram766_left 0 0 3 7 (98555108548923) true).map Grid.toRows)
def box27686_13_gram767_right : Option (Grid 12) := box27686_13_gram767_rightRows.map Grid.ofRows
theorem box27686_13_gram767_right_eq : splitChild? row27686Orientation.signs box27686_13_gram766_left 0 0 3 7 (98555108548923) true = box27686_13_gram767_right := by decide +kernel

theorem box27686_13_gram792_run : box27686_13_gram766_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram766_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram766_right

def box27686_13_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram766_right 0 0 3 7 (98555108548923) false).map Grid.toRows)
def box27686_13_gram792_left : Option (Grid 12) := box27686_13_gram792_leftRows.map Grid.ofRows
theorem box27686_13_gram792_left_eq : splitChild? row27686Orientation.signs box27686_13_gram766_right 0 0 3 7 (98555108548923) false = box27686_13_gram792_left := by decide +kernel

def box27686_13_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram766_right 0 0 3 7 (98555108548923) true).map Grid.toRows)
def box27686_13_gram792_right : Option (Grid 12) := box27686_13_gram792_rightRows.map Grid.ofRows
theorem box27686_13_gram792_right_eq : splitChild? row27686Orientation.signs box27686_13_gram766_right 0 0 3 7 (98555108548923) true = box27686_13_gram792_right := by decide +kernel

theorem box27686_13_gram821_run : box27686_13_gram531_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram531_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram531_right

def box27686_13_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram531_right 0 0 3 7 (62615499902883) false).map Grid.toRows)
def box27686_13_gram821_left : Option (Grid 12) := box27686_13_gram821_leftRows.map Grid.ofRows
theorem box27686_13_gram821_left_eq : splitChild? row27686Orientation.signs box27686_13_gram531_right 0 0 3 7 (62615499902883) false = box27686_13_gram821_left := by decide +kernel

def box27686_13_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram531_right 0 0 3 7 (62615499902883) true).map Grid.toRows)
def box27686_13_gram821_right : Option (Grid 12) := box27686_13_gram821_rightRows.map Grid.ofRows
theorem box27686_13_gram821_right_eq : splitChild? row27686Orientation.signs box27686_13_gram531_right 0 0 3 7 (62615499902883) true = box27686_13_gram821_right := by decide +kernel

theorem box27686_13_gram822_run : box27686_13_gram821_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram821_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram821_left

def box27686_13_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram821_left 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram822_left : Option (Grid 12) := box27686_13_gram822_leftRows.map Grid.ofRows
theorem box27686_13_gram822_left_eq : splitChild? row27686Orientation.signs box27686_13_gram821_left 0 0 1 7 (-67047317874558) false = box27686_13_gram822_left := by decide +kernel

def box27686_13_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram821_left 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram822_right : Option (Grid 12) := box27686_13_gram822_rightRows.map Grid.ofRows
theorem box27686_13_gram822_right_eq : splitChild? row27686Orientation.signs box27686_13_gram821_left 0 0 1 7 (-67047317874558) true = box27686_13_gram822_right := by decide +kernel

theorem box27686_13_gram823_run : box27686_13_gram822_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram822_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram822_left

def box27686_13_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram822_left 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram823_left : Option (Grid 12) := box27686_13_gram823_leftRows.map Grid.ofRows
theorem box27686_13_gram823_left_eq : splitChild? row27686Orientation.signs box27686_13_gram822_left 0 0 1 10 (159931728949547) false = box27686_13_gram823_left := by decide +kernel

def box27686_13_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram822_left 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram823_right : Option (Grid 12) := box27686_13_gram823_rightRows.map Grid.ofRows
theorem box27686_13_gram823_right_eq : splitChild? row27686Orientation.signs box27686_13_gram822_left 0 0 1 10 (159931728949547) true = box27686_13_gram823_right := by decide +kernel

def box27686_13_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram823_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_13_gram824_run0 : Option (Grid 12) := box27686_13_gram824_run0Rows.map Grid.ofRows
theorem box27686_13_gram824_run0_eq : (box27686_13_gram823_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_13_gram824_run0 := by decide +kernel

theorem box27686_13_gram824_run : box27686_13_gram823_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_13_gram824_run0 :=
  box27686_13_gram824_run0_eq

def box27686_13_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_run0 0 0 3 7 (38655760805523) false).map Grid.toRows)
def box27686_13_gram824_left : Option (Grid 12) := box27686_13_gram824_leftRows.map Grid.ofRows
theorem box27686_13_gram824_left_eq : splitChild? row27686Orientation.signs box27686_13_gram824_run0 0 0 3 7 (38655760805523) false = box27686_13_gram824_left := by decide +kernel

def box27686_13_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_run0 0 0 3 7 (38655760805523) true).map Grid.toRows)
def box27686_13_gram824_right : Option (Grid 12) := box27686_13_gram824_rightRows.map Grid.ofRows
theorem box27686_13_gram824_right_eq : splitChild? row27686Orientation.signs box27686_13_gram824_run0 0 0 3 7 (38655760805523) true = box27686_13_gram824_right := by decide +kernel

theorem box27686_13_gram825_run : box27686_13_gram824_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram824_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram824_left

def box27686_13_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram825_left : Option (Grid 12) := box27686_13_gram825_leftRows.map Grid.ofRows
theorem box27686_13_gram825_left_eq : splitChild? row27686Orientation.signs box27686_13_gram824_left 0 0 1 7 (-90268420643306) false = box27686_13_gram825_left := by decide +kernel

def box27686_13_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram825_right : Option (Grid 12) := box27686_13_gram825_rightRows.map Grid.ofRows
theorem box27686_13_gram825_right_eq : splitChild? row27686Orientation.signs box27686_13_gram824_left 0 0 1 7 (-90268420643306) true = box27686_13_gram825_right := by decide +kernel

def box27686_13_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram825_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_13_gram851_run0 : Option (Grid 12) := box27686_13_gram851_run0Rows.map Grid.ofRows
theorem box27686_13_gram851_run0_eq : (box27686_13_gram825_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_13_gram851_run0 := by decide +kernel

theorem box27686_13_gram851_run : box27686_13_gram825_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_13_gram851_run0 :=
  box27686_13_gram851_run0_eq

def box27686_13_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram851_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram851_left : Option (Grid 12) := box27686_13_gram851_leftRows.map Grid.ofRows
theorem box27686_13_gram851_left_eq : splitChild? row27686Orientation.signs box27686_13_gram851_run0 0 0 1 10 (136710626180799) false = box27686_13_gram851_left := by decide +kernel

def box27686_13_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram851_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram851_right : Option (Grid 12) := box27686_13_gram851_rightRows.map Grid.ofRows
theorem box27686_13_gram851_right_eq : splitChild? row27686Orientation.signs box27686_13_gram851_run0 0 0 1 10 (136710626180799) true = box27686_13_gram851_right := by decide +kernel

theorem box27686_13_gram878_run : box27686_13_gram824_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram824_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram824_right

def box27686_13_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram878_left : Option (Grid 12) := box27686_13_gram878_leftRows.map Grid.ofRows
theorem box27686_13_gram878_left_eq : splitChild? row27686Orientation.signs box27686_13_gram824_right 0 0 1 7 (-90268420643306) false = box27686_13_gram878_left := by decide +kernel

def box27686_13_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram824_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram878_right : Option (Grid 12) := box27686_13_gram878_rightRows.map Grid.ofRows
theorem box27686_13_gram878_right_eq : splitChild? row27686Orientation.signs box27686_13_gram824_right 0 0 1 7 (-90268420643306) true = box27686_13_gram878_right := by decide +kernel

def box27686_13_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram823_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_13_gram917_run0 : Option (Grid 12) := box27686_13_gram917_run0Rows.map Grid.ofRows
theorem box27686_13_gram917_run0_eq : (box27686_13_gram823_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_13_gram917_run0 := by decide +kernel

theorem box27686_13_gram917_run : box27686_13_gram823_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_13_gram917_run0 :=
  box27686_13_gram917_run0_eq

def box27686_13_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram917_run0 0 0 3 7 (38655760805523) false).map Grid.toRows)
def box27686_13_gram917_left : Option (Grid 12) := box27686_13_gram917_leftRows.map Grid.ofRows
theorem box27686_13_gram917_left_eq : splitChild? row27686Orientation.signs box27686_13_gram917_run0 0 0 3 7 (38655760805523) false = box27686_13_gram917_left := by decide +kernel

def box27686_13_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram917_run0 0 0 3 7 (38655760805523) true).map Grid.toRows)
def box27686_13_gram917_right : Option (Grid 12) := box27686_13_gram917_rightRows.map Grid.ofRows
theorem box27686_13_gram917_right_eq : splitChild? row27686Orientation.signs box27686_13_gram917_run0 0 0 3 7 (38655760805523) true = box27686_13_gram917_right := by decide +kernel

def box27686_13_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram917_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_13_gram918_run0 : Option (Grid 12) := box27686_13_gram918_run0Rows.map Grid.ofRows
theorem box27686_13_gram918_run0_eq : (box27686_13_gram917_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_13_gram918_run0 := by decide +kernel

theorem box27686_13_gram918_run : box27686_13_gram917_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_13_gram918_run0 :=
  box27686_13_gram918_run0_eq

def box27686_13_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram918_run0 0 0 1 10 (183152831718295) false).map Grid.toRows)
def box27686_13_gram918_left : Option (Grid 12) := box27686_13_gram918_leftRows.map Grid.ofRows
theorem box27686_13_gram918_left_eq : splitChild? row27686Orientation.signs box27686_13_gram918_run0 0 0 1 10 (183152831718295) false = box27686_13_gram918_left := by decide +kernel

def box27686_13_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram918_run0 0 0 1 10 (183152831718295) true).map Grid.toRows)
def box27686_13_gram918_right : Option (Grid 12) := box27686_13_gram918_rightRows.map Grid.ofRows
theorem box27686_13_gram918_right_eq : splitChild? row27686Orientation.signs box27686_13_gram918_run0 0 0 1 10 (183152831718295) true = box27686_13_gram918_right := by decide +kernel

def box27686_13_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram918_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
def box27686_13_gram919_run0 : Option (Grid 12) := box27686_13_gram919_run0Rows.map Grid.ofRows
theorem box27686_13_gram919_run0_eq : (box27686_13_gram918_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_13_gram919_run0 := by decide +kernel

theorem box27686_13_gram919_run : box27686_13_gram918_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_13_gram919_run0 :=
  box27686_13_gram919_run0_eq

def box27686_13_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram919_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram919_left : Option (Grid 12) := box27686_13_gram919_leftRows.map Grid.ofRows
theorem box27686_13_gram919_left_eq : splitChild? row27686Orientation.signs box27686_13_gram919_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram919_left := by decide +kernel

def box27686_13_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram919_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram919_right : Option (Grid 12) := box27686_13_gram919_rightRows.map Grid.ofRows
theorem box27686_13_gram919_right_eq : splitChild? row27686Orientation.signs box27686_13_gram919_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram919_right := by decide +kernel

theorem box27686_13_gram952_run : box27686_13_gram822_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram822_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram822_right

def box27686_13_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram822_right 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram952_left : Option (Grid 12) := box27686_13_gram952_leftRows.map Grid.ofRows
theorem box27686_13_gram952_left_eq : splitChild? row27686Orientation.signs box27686_13_gram822_right 0 0 1 10 (159931728949547) false = box27686_13_gram952_left := by decide +kernel

def box27686_13_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram822_right 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram952_right : Option (Grid 12) := box27686_13_gram952_rightRows.map Grid.ofRows
theorem box27686_13_gram952_right_eq : splitChild? row27686Orientation.signs box27686_13_gram822_right 0 0 1 10 (159931728949547) true = box27686_13_gram952_right := by decide +kernel

theorem box27686_13_gram953_run : box27686_13_gram952_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram952_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram952_left

def box27686_13_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram952_left 0 0 3 7 (38655760805523) false).map Grid.toRows)
def box27686_13_gram953_left : Option (Grid 12) := box27686_13_gram953_leftRows.map Grid.ofRows
theorem box27686_13_gram953_left_eq : splitChild? row27686Orientation.signs box27686_13_gram952_left 0 0 3 7 (38655760805523) false = box27686_13_gram953_left := by decide +kernel

def box27686_13_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram952_left 0 0 3 7 (38655760805523) true).map Grid.toRows)
def box27686_13_gram953_right : Option (Grid 12) := box27686_13_gram953_rightRows.map Grid.ofRows
theorem box27686_13_gram953_right_eq : splitChild? row27686Orientation.signs box27686_13_gram952_left 0 0 3 7 (38655760805523) true = box27686_13_gram953_right := by decide +kernel

def box27686_13_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram953_left.bind (run row27686Orientation.signs 3 0x217332707031))).map Grid.toRows)
def box27686_13_gram954_run0 : Option (Grid 12) := box27686_13_gram954_run0Rows.map Grid.ofRows
theorem box27686_13_gram954_run0_eq : (box27686_13_gram953_left.bind (run row27686Orientation.signs 3 0x217332707031)) = box27686_13_gram954_run0 := by decide +kernel

theorem box27686_13_gram954_run : box27686_13_gram953_left.bind (run row27686Orientation.signs 3 0x217332707031) = box27686_13_gram954_run0 :=
  box27686_13_gram954_run0_eq

def box27686_13_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram954_run0 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram954_left : Option (Grid 12) := box27686_13_gram954_leftRows.map Grid.ofRows
theorem box27686_13_gram954_left_eq : splitChild? row27686Orientation.signs box27686_13_gram954_run0 0 0 1 7 (-43826215105810) false = box27686_13_gram954_left := by decide +kernel

def box27686_13_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram954_run0 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram954_right : Option (Grid 12) := box27686_13_gram954_rightRows.map Grid.ofRows
theorem box27686_13_gram954_right_eq : splitChild? row27686Orientation.signs box27686_13_gram954_run0 0 0 1 7 (-43826215105810) true = box27686_13_gram954_right := by decide +kernel

def box27686_13_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram954_left.bind (run row27686Orientation.signs 17 0x63723210217332102130321021733210217321303210217321303210217321303210))).map Grid.toRows)
def box27686_13_gram955_run0 : Option (Grid 12) := box27686_13_gram955_run0Rows.map Grid.ofRows
theorem box27686_13_gram955_run0_eq : (box27686_13_gram954_left.bind (run row27686Orientation.signs 17 0x63723210217332102130321021733210217321303210217321303210217321303210)) = box27686_13_gram955_run0 := by decide +kernel

theorem box27686_13_gram955_run : box27686_13_gram954_left.bind (run row27686Orientation.signs 17 0x63723210217332102130321021733210217321303210217321303210217321303210) = box27686_13_gram955_run0 :=
  box27686_13_gram955_run0_eq

def box27686_13_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram955_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram955_left : Option (Grid 12) := box27686_13_gram955_leftRows.map Grid.ofRows
theorem box27686_13_gram955_left_eq : splitChild? row27686Orientation.signs box27686_13_gram955_run0 0 0 1 10 (136710626180799) false = box27686_13_gram955_left := by decide +kernel

def box27686_13_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram955_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram955_right : Option (Grid 12) := box27686_13_gram955_rightRows.map Grid.ofRows
theorem box27686_13_gram955_right_eq : splitChild? row27686Orientation.signs box27686_13_gram955_run0 0 0 1 10 (136710626180799) true = box27686_13_gram955_right := by decide +kernel

theorem box27686_13_gram981_run : box27686_13_gram953_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram953_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram953_right

def box27686_13_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram953_right 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram981_left : Option (Grid 12) := box27686_13_gram981_leftRows.map Grid.ofRows
theorem box27686_13_gram981_left_eq : splitChild? row27686Orientation.signs box27686_13_gram953_right 0 0 1 7 (-43826215105810) false = box27686_13_gram981_left := by decide +kernel

def box27686_13_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram953_right 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram981_right : Option (Grid 12) := box27686_13_gram981_rightRows.map Grid.ofRows
theorem box27686_13_gram981_right_eq : splitChild? row27686Orientation.signs box27686_13_gram953_right 0 0 1 7 (-43826215105810) true = box27686_13_gram981_right := by decide +kernel

theorem box27686_13_gram982_run : box27686_13_gram981_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram981_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram981_left

def box27686_13_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram981_left 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram982_left : Option (Grid 12) := box27686_13_gram982_leftRows.map Grid.ofRows
theorem box27686_13_gram982_left_eq : splitChild? row27686Orientation.signs box27686_13_gram981_left 0 0 1 10 (136710626180799) false = box27686_13_gram982_left := by decide +kernel

def box27686_13_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram981_left 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram982_right : Option (Grid 12) := box27686_13_gram982_rightRows.map Grid.ofRows
theorem box27686_13_gram982_right_eq : splitChild? row27686Orientation.signs box27686_13_gram981_left 0 0 1 10 (136710626180799) true = box27686_13_gram982_right := by decide +kernel

theorem box27686_13_gram1051_run : box27686_13_gram821_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram821_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram821_right

def box27686_13_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram821_right 0 0 1 7 (-67047317874558) false).map Grid.toRows)
def box27686_13_gram1051_left : Option (Grid 12) := box27686_13_gram1051_leftRows.map Grid.ofRows
theorem box27686_13_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_13_gram821_right 0 0 1 7 (-67047317874558) false = box27686_13_gram1051_left := by decide +kernel

def box27686_13_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram821_right 0 0 1 7 (-67047317874558) true).map Grid.toRows)
def box27686_13_gram1051_right : Option (Grid 12) := box27686_13_gram1051_rightRows.map Grid.ofRows
theorem box27686_13_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_13_gram821_right 0 0 1 7 (-67047317874558) true = box27686_13_gram1051_right := by decide +kernel

theorem box27686_13_gram1052_run : box27686_13_gram1051_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1051_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1051_left

def box27686_13_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1051_left 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram1052_left : Option (Grid 12) := box27686_13_gram1052_leftRows.map Grid.ofRows
theorem box27686_13_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1051_left 0 0 1 10 (159931728949547) false = box27686_13_gram1052_left := by decide +kernel

def box27686_13_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1051_left 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram1052_right : Option (Grid 12) := box27686_13_gram1052_rightRows.map Grid.ofRows
theorem box27686_13_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1051_left 0 0 1 10 (159931728949547) true = box27686_13_gram1052_right := by decide +kernel

theorem box27686_13_gram1053_run : box27686_13_gram1052_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1052_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1052_left

def box27686_13_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1052_left 0 0 3 7 (86575239000243) false).map Grid.toRows)
def box27686_13_gram1053_left : Option (Grid 12) := box27686_13_gram1053_leftRows.map Grid.ofRows
theorem box27686_13_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1052_left 0 0 3 7 (86575239000243) false = box27686_13_gram1053_left := by decide +kernel

def box27686_13_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1052_left 0 0 3 7 (86575239000243) true).map Grid.toRows)
def box27686_13_gram1053_right : Option (Grid 12) := box27686_13_gram1053_rightRows.map Grid.ofRows
theorem box27686_13_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1052_left 0 0 3 7 (86575239000243) true = box27686_13_gram1053_right := by decide +kernel

theorem box27686_13_gram1054_run : box27686_13_gram1053_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1053_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1053_left

def box27686_13_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1053_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
def box27686_13_gram1054_left : Option (Grid 12) := box27686_13_gram1054_leftRows.map Grid.ofRows
theorem box27686_13_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1053_left 0 0 1 7 (-90268420643306) false = box27686_13_gram1054_left := by decide +kernel

def box27686_13_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1053_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
def box27686_13_gram1054_right : Option (Grid 12) := box27686_13_gram1054_rightRows.map Grid.ofRows
theorem box27686_13_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1053_left 0 0 1 7 (-90268420643306) true = box27686_13_gram1054_right := by decide +kernel

theorem box27686_13_gram1105_run : box27686_13_gram1051_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1051_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1051_right

def box27686_13_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1051_right 0 0 1 10 (159931728949547) false).map Grid.toRows)
def box27686_13_gram1105_left : Option (Grid 12) := box27686_13_gram1105_leftRows.map Grid.ofRows
theorem box27686_13_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1051_right 0 0 1 10 (159931728949547) false = box27686_13_gram1105_left := by decide +kernel

def box27686_13_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1051_right 0 0 1 10 (159931728949547) true).map Grid.toRows)
def box27686_13_gram1105_right : Option (Grid 12) := box27686_13_gram1105_rightRows.map Grid.ofRows
theorem box27686_13_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1051_right 0 0 1 10 (159931728949547) true = box27686_13_gram1105_right := by decide +kernel

theorem box27686_13_gram1106_run : box27686_13_gram1105_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1105_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1105_left

def box27686_13_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1105_left 0 0 3 7 (86575239000243) false).map Grid.toRows)
def box27686_13_gram1106_left : Option (Grid 12) := box27686_13_gram1106_leftRows.map Grid.ofRows
theorem box27686_13_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1105_left 0 0 3 7 (86575239000243) false = box27686_13_gram1106_left := by decide +kernel

def box27686_13_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1105_left 0 0 3 7 (86575239000243) true).map Grid.toRows)
def box27686_13_gram1106_right : Option (Grid 12) := box27686_13_gram1106_rightRows.map Grid.ofRows
theorem box27686_13_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1105_left 0 0 3 7 (86575239000243) true = box27686_13_gram1106_right := by decide +kernel

theorem box27686_13_gram1107_run : box27686_13_gram1106_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1106_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1106_left

def box27686_13_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1106_left 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram1107_left : Option (Grid 12) := box27686_13_gram1107_leftRows.map Grid.ofRows
theorem box27686_13_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1106_left 0 0 1 7 (-43826215105810) false = box27686_13_gram1107_left := by decide +kernel

def box27686_13_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1106_left 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram1107_right : Option (Grid 12) := box27686_13_gram1107_rightRows.map Grid.ofRows
theorem box27686_13_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1106_left 0 0 1 7 (-43826215105810) true = box27686_13_gram1107_right := by decide +kernel

def box27686_13_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1107_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_13_gram1108_run0 : Option (Grid 12) := box27686_13_gram1108_run0Rows.map Grid.ofRows
theorem box27686_13_gram1108_run0_eq : (box27686_13_gram1107_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_13_gram1108_run0 := by decide +kernel

theorem box27686_13_gram1108_run : box27686_13_gram1107_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_13_gram1108_run0 :=
  box27686_13_gram1108_run0_eq

def box27686_13_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1108_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram1108_left : Option (Grid 12) := box27686_13_gram1108_leftRows.map Grid.ofRows
theorem box27686_13_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1108_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1108_left := by decide +kernel

def box27686_13_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1108_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram1108_right : Option (Grid 12) := box27686_13_gram1108_rightRows.map Grid.ofRows
theorem box27686_13_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1108_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1108_right := by decide +kernel

theorem box27686_13_gram1166_run : box27686_13_gram1106_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1106_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1106_right

def box27686_13_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1106_right 0 0 1 7 (-43826215105810) false).map Grid.toRows)
def box27686_13_gram1166_left : Option (Grid 12) := box27686_13_gram1166_leftRows.map Grid.ofRows
theorem box27686_13_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1106_right 0 0 1 7 (-43826215105810) false = box27686_13_gram1166_left := by decide +kernel

def box27686_13_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1106_right 0 0 1 7 (-43826215105810) true).map Grid.toRows)
def box27686_13_gram1166_right : Option (Grid 12) := box27686_13_gram1166_rightRows.map Grid.ofRows
theorem box27686_13_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1106_right 0 0 1 7 (-43826215105810) true = box27686_13_gram1166_right := by decide +kernel

def box27686_13_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1166_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_13_gram1167_run0 : Option (Grid 12) := box27686_13_gram1167_run0Rows.map Grid.ofRows
theorem box27686_13_gram1167_run0_eq : (box27686_13_gram1166_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram1167_run0 := by decide +kernel

theorem box27686_13_gram1167_run : box27686_13_gram1166_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram1167_run0 :=
  box27686_13_gram1167_run0_eq

def box27686_13_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1167_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
def box27686_13_gram1167_left : Option (Grid 12) := box27686_13_gram1167_leftRows.map Grid.ofRows
theorem box27686_13_gram1167_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1167_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1167_left := by decide +kernel

def box27686_13_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1167_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
def box27686_13_gram1167_right : Option (Grid 12) := box27686_13_gram1167_rightRows.map Grid.ofRows
theorem box27686_13_gram1167_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1167_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1167_right := by decide +kernel

theorem box27686_13_gram1224_run : box27686_13_gram448_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram448_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram448_right

def box27686_13_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram448_right 0 0 1 10 (113489523412052) false).map Grid.toRows)
def box27686_13_gram1224_left : Option (Grid 12) := box27686_13_gram1224_leftRows.map Grid.ofRows
theorem box27686_13_gram1224_left_eq : splitChild? row27686Orientation.signs box27686_13_gram448_right 0 0 1 10 (113489523412052) false = box27686_13_gram1224_left := by decide +kernel

def box27686_13_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram448_right 0 0 1 10 (113489523412052) true).map Grid.toRows)
def box27686_13_gram1224_right : Option (Grid 12) := box27686_13_gram1224_rightRows.map Grid.ofRows
theorem box27686_13_gram1224_right_eq : splitChild? row27686Orientation.signs box27686_13_gram448_right 0 0 1 10 (113489523412052) true = box27686_13_gram1224_right := by decide +kernel

theorem box27686_13_gram1225_run : box27686_13_gram1224_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1224_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1224_left

def box27686_13_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1224_left 0 0 1 7 (-86265694721959) false).map Grid.toRows)
def box27686_13_gram1225_left : Option (Grid 12) := box27686_13_gram1225_leftRows.map Grid.ofRows
theorem box27686_13_gram1225_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1224_left 0 0 1 7 (-86265694721959) false = box27686_13_gram1225_left := by decide +kernel

def box27686_13_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1224_left 0 0 1 7 (-86265694721959) true).map Grid.toRows)
def box27686_13_gram1225_right : Option (Grid 12) := box27686_13_gram1225_rightRows.map Grid.ofRows
theorem box27686_13_gram1225_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1224_left 0 0 1 7 (-86265694721959) true = box27686_13_gram1225_right := by decide +kernel

theorem box27686_13_gram1227_run : box27686_13_gram1225_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1225_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1225_right

def box27686_13_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1225_right 0 0 3 7 (158454456292323) false).map Grid.toRows)
def box27686_13_gram1227_left : Option (Grid 12) := box27686_13_gram1227_leftRows.map Grid.ofRows
theorem box27686_13_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1225_right 0 0 3 7 (158454456292323) false = box27686_13_gram1227_left := by decide +kernel

def box27686_13_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1225_right 0 0 3 7 (158454456292323) true).map Grid.toRows)
def box27686_13_gram1227_right : Option (Grid 12) := box27686_13_gram1227_rightRows.map Grid.ofRows
theorem box27686_13_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1225_right 0 0 3 7 (158454456292323) true = box27686_13_gram1227_right := by decide +kernel

theorem box27686_13_gram1228_run : box27686_13_gram1227_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1227_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1227_left

def box27686_13_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1227_left 0 0 1 10 (67047317874557) false).map Grid.toRows)
def box27686_13_gram1228_left : Option (Grid 12) := box27686_13_gram1228_leftRows.map Grid.ofRows
theorem box27686_13_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1227_left 0 0 1 10 (67047317874557) false = box27686_13_gram1228_left := by decide +kernel

def box27686_13_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1227_left 0 0 1 10 (67047317874557) true).map Grid.toRows)
def box27686_13_gram1228_right : Option (Grid 12) := box27686_13_gram1228_rightRows.map Grid.ofRows
theorem box27686_13_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1227_left 0 0 1 10 (67047317874557) true = box27686_13_gram1228_right := by decide +kernel

def box27686_13_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1228_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_13_gram1242_run0 : Option (Grid 12) := box27686_13_gram1242_run0Rows.map Grid.ofRows
theorem box27686_13_gram1242_run0_eq : (box27686_13_gram1228_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_13_gram1242_run0 := by decide +kernel

theorem box27686_13_gram1242_run : box27686_13_gram1228_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_13_gram1242_run0 :=
  box27686_13_gram1242_run0_eq

def box27686_13_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1242_run0 0 0 1 7 (-53435403529511) false).map Grid.toRows)
def box27686_13_gram1242_left : Option (Grid 12) := box27686_13_gram1242_leftRows.map Grid.ofRows
theorem box27686_13_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1242_run0 0 0 1 7 (-53435403529511) false = box27686_13_gram1242_left := by decide +kernel

def box27686_13_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1242_run0 0 0 1 7 (-53435403529511) true).map Grid.toRows)
def box27686_13_gram1242_right : Option (Grid 12) := box27686_13_gram1242_rightRows.map Grid.ofRows
theorem box27686_13_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1242_run0 0 0 1 7 (-53435403529511) true = box27686_13_gram1242_right := by decide +kernel

def box27686_13_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1242_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
def box27686_13_gram1248_run0 : Option (Grid 12) := box27686_13_gram1248_run0Rows.map Grid.ofRows
theorem box27686_13_gram1248_run0_eq : (box27686_13_gram1242_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_13_gram1248_run0 := by decide +kernel

theorem box27686_13_gram1248_run : box27686_13_gram1242_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_13_gram1248_run0 :=
  box27686_13_gram1248_run0_eq

def box27686_13_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1248_run0 0 0 3 7 (134494717194963) false).map Grid.toRows)
def box27686_13_gram1248_left : Option (Grid 12) := box27686_13_gram1248_leftRows.map Grid.ofRows
theorem box27686_13_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1248_run0 0 0 3 7 (134494717194963) false = box27686_13_gram1248_left := by decide +kernel

def box27686_13_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1248_run0 0 0 3 7 (134494717194963) true).map Grid.toRows)
def box27686_13_gram1248_right : Option (Grid 12) := box27686_13_gram1248_rightRows.map Grid.ofRows
theorem box27686_13_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1248_run0 0 0 3 7 (134494717194963) true = box27686_13_gram1248_right := by decide +kernel

theorem box27686_13_gram1249_run : box27686_13_gram1248_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1248_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1248_left

def box27686_13_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1248_left 0 0 1 10 (90268420643304) false).map Grid.toRows)
def box27686_13_gram1249_left : Option (Grid 12) := box27686_13_gram1249_leftRows.map Grid.ofRows
theorem box27686_13_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1248_left 0 0 1 10 (90268420643304) false = box27686_13_gram1249_left := by decide +kernel

def box27686_13_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1248_left 0 0 1 10 (90268420643304) true).map Grid.toRows)
def box27686_13_gram1249_right : Option (Grid 12) := box27686_13_gram1249_rightRows.map Grid.ofRows
theorem box27686_13_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1248_left 0 0 1 10 (90268420643304) true = box27686_13_gram1249_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
