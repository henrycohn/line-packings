module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27970_15_start : Option (Grid 12) := box27970_15_startRows.map Grid.ofRows
theorem box27970_15_start_eq : (some (angleStart row27970Pattern row27970Cuts (209329421742506, 209698857649439))) = box27970_15_start := by decide +kernel

def box27970_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_start.bind (run row27970Orientation.signs 11 0x21303210213032102130321021303210a395b1958271))).map Grid.toRows)
def box27970_15_gram0_run0 : Option (Grid 12) := box27970_15_gram0_run0Rows.map Grid.ofRows
theorem box27970_15_gram0_run0_eq : (box27970_15_start.bind (run row27970Orientation.signs 11 0x21303210213032102130321021303210a395b1958271)) = box27970_15_gram0_run0 := by decide +kernel

theorem box27970_15_gram0_run : box27970_15_start.bind (run row27970Orientation.signs 11 0x21303210213032102130321021303210a395b1958271) = box27970_15_gram0_run0 :=
  box27970_15_gram0_run0_eq

def box27970_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
def box27970_15_gram0_left : Option (Grid 12) := box27970_15_gram0_leftRows.map Grid.ofRows
theorem box27970_15_gram0_left_eq : splitChild? row27970Orientation.signs box27970_15_gram0_run0 0 0 3 11 (-119787614801521) false = box27970_15_gram0_left := by decide +kernel

def box27970_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
def box27970_15_gram0_right : Option (Grid 12) := box27970_15_gram0_rightRows.map Grid.ofRows
theorem box27970_15_gram0_right_eq : splitChild? row27970Orientation.signs box27970_15_gram0_run0 0 0 3 11 (-119787614801521) true = box27970_15_gram0_right := by decide +kernel

def box27970_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram0_left.bind (run row27970Orientation.signs 1 0xb183))).map Grid.toRows)
def box27970_15_gram1_run0 : Option (Grid 12) := box27970_15_gram1_run0Rows.map Grid.ofRows
theorem box27970_15_gram1_run0_eq : (box27970_15_gram0_left.bind (run row27970Orientation.signs 1 0xb183)) = box27970_15_gram1_run0 := by decide +kernel

theorem box27970_15_gram1_run : box27970_15_gram0_left.bind (run row27970Orientation.signs 1 0xb183) = box27970_15_gram1_run0 :=
  box27970_15_gram1_run0_eq

def box27970_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram1_run0 0 0 1 11 (80381435670207) false).map Grid.toRows)
def box27970_15_gram1_left : Option (Grid 12) := box27970_15_gram1_leftRows.map Grid.ofRows
theorem box27970_15_gram1_left_eq : splitChild? row27970Orientation.signs box27970_15_gram1_run0 0 0 1 11 (80381435670207) false = box27970_15_gram1_left := by decide +kernel

def box27970_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram1_run0 0 0 1 11 (80381435670207) true).map Grid.toRows)
def box27970_15_gram1_right : Option (Grid 12) := box27970_15_gram1_rightRows.map Grid.ofRows
theorem box27970_15_gram1_right_eq : splitChild? row27970Orientation.signs box27970_15_gram1_run0 0 0 1 11 (80381435670207) true = box27970_15_gram1_right := by decide +kernel

theorem box27970_15_gram2_run : box27970_15_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram1_left

def box27970_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram1_left 0 0 3 11 (-164743236225480) false).map Grid.toRows)
def box27970_15_gram2_left : Option (Grid 12) := box27970_15_gram2_leftRows.map Grid.ofRows
theorem box27970_15_gram2_left_eq : splitChild? row27970Orientation.signs box27970_15_gram1_left 0 0 3 11 (-164743236225480) false = box27970_15_gram2_left := by decide +kernel

def box27970_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram1_left 0 0 3 11 (-164743236225480) true).map Grid.toRows)
def box27970_15_gram2_right : Option (Grid 12) := box27970_15_gram2_rightRows.map Grid.ofRows
theorem box27970_15_gram2_right_eq : splitChild? row27970Orientation.signs box27970_15_gram1_left 0 0 3 11 (-164743236225480) true = box27970_15_gram2_right := by decide +kernel

theorem box27970_15_gram4_run : box27970_15_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram2_right

def box27970_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram2_right 0 0 1 11 (55128903811904) false).map Grid.toRows)
def box27970_15_gram4_left : Option (Grid 12) := box27970_15_gram4_leftRows.map Grid.ofRows
theorem box27970_15_gram4_left_eq : splitChild? row27970Orientation.signs box27970_15_gram2_right 0 0 1 11 (55128903811904) false = box27970_15_gram4_left := by decide +kernel

def box27970_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram2_right 0 0 1 11 (55128903811904) true).map Grid.toRows)
def box27970_15_gram4_right : Option (Grid 12) := box27970_15_gram4_rightRows.map Grid.ofRows
theorem box27970_15_gram4_right_eq : splitChild? row27970Orientation.signs box27970_15_gram2_right 0 0 1 11 (55128903811904) true = box27970_15_gram4_right := by decide +kernel

theorem box27970_15_gram38_run : box27970_15_gram0_right.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram0_right :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram0_right

def box27970_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram0_right 0 0 1 11 (113967486704656) false).map Grid.toRows)
def box27970_15_gram38_left : Option (Grid 12) := box27970_15_gram38_leftRows.map Grid.ofRows
theorem box27970_15_gram38_left_eq : splitChild? row27970Orientation.signs box27970_15_gram0_right 0 0 1 11 (113967486704656) false = box27970_15_gram38_left := by decide +kernel

def box27970_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram0_right 0 0 1 11 (113967486704656) true).map Grid.toRows)
def box27970_15_gram38_right : Option (Grid 12) := box27970_15_gram38_rightRows.map Grid.ofRows
theorem box27970_15_gram38_right_eq : splitChild? row27970Orientation.signs box27970_15_gram0_right 0 0 1 11 (113967486704656) true = box27970_15_gram38_right := by decide +kernel

theorem box27970_15_gram39_run : box27970_15_gram38_left.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram38_left :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram38_left

def box27970_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram38_left 0 0 3 11 (-74831993377562) false).map Grid.toRows)
def box27970_15_gram39_left : Option (Grid 12) := box27970_15_gram39_leftRows.map Grid.ofRows
theorem box27970_15_gram39_left_eq : splitChild? row27970Orientation.signs box27970_15_gram38_left 0 0 3 11 (-74831993377562) false = box27970_15_gram39_left := by decide +kernel

def box27970_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram38_left 0 0 3 11 (-74831993377562) true).map Grid.toRows)
def box27970_15_gram39_right : Option (Grid 12) := box27970_15_gram39_rightRows.map Grid.ofRows
theorem box27970_15_gram39_right_eq : splitChild? row27970Orientation.signs box27970_15_gram38_left 0 0 3 11 (-74831993377562) true = box27970_15_gram39_right := by decide +kernel

theorem box27970_15_gram40_run : box27970_15_gram39_left.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram39_left :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram39_left

def box27970_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram39_left 0 0 1 11 (71921929329129) false).map Grid.toRows)
def box27970_15_gram40_left : Option (Grid 12) := box27970_15_gram40_leftRows.map Grid.ofRows
theorem box27970_15_gram40_left_eq : splitChild? row27970Orientation.signs box27970_15_gram39_left 0 0 1 11 (71921929329129) false = box27970_15_gram40_left := by decide +kernel

def box27970_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram39_left 0 0 1 11 (71921929329129) true).map Grid.toRows)
def box27970_15_gram40_right : Option (Grid 12) := box27970_15_gram40_rightRows.map Grid.ofRows
theorem box27970_15_gram40_right_eq : splitChild? row27970Orientation.signs box27970_15_gram39_left 0 0 1 11 (71921929329129) true = box27970_15_gram40_right := by decide +kernel

theorem box27970_15_gram41_run : box27970_15_gram40_left.bind (run row27970Orientation.signs 0 0x0) = box27970_15_gram40_left :=
  run_from_zero row27970Orientation.signs 0 box27970_15_gram40_left

def box27970_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram40_left 0 0 3 11 (-97309804089542) false).map Grid.toRows)
def box27970_15_gram41_left : Option (Grid 12) := box27970_15_gram41_leftRows.map Grid.ofRows
theorem box27970_15_gram41_left_eq : splitChild? row27970Orientation.signs box27970_15_gram40_left 0 0 3 11 (-97309804089542) false = box27970_15_gram41_left := by decide +kernel

def box27970_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram40_left 0 0 3 11 (-97309804089542) true).map Grid.toRows)
def box27970_15_gram41_right : Option (Grid 12) := box27970_15_gram41_rightRows.map Grid.ofRows
theorem box27970_15_gram41_right_eq : splitChild? row27970Orientation.signs box27970_15_gram40_left 0 0 3 11 (-97309804089542) true = box27970_15_gram41_right := by decide +kernel

def box27970_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram40_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
def box27970_15_gram74_run0 : Option (Grid 12) := box27970_15_gram74_run0Rows.map Grid.ofRows
theorem box27970_15_gram74_run0_eq : (box27970_15_gram40_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_15_gram74_run0 := by decide +kernel

theorem box27970_15_gram74_run : box27970_15_gram40_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_15_gram74_run0 :=
  box27970_15_gram74_run0_eq

def box27970_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram74_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
def box27970_15_gram74_left : Option (Grid 12) := box27970_15_gram74_leftRows.map Grid.ofRows
theorem box27970_15_gram74_left_eq : splitChild? row27970Orientation.signs box27970_15_gram74_run0 0 0 3 11 (-97309804089542) false = box27970_15_gram74_left := by decide +kernel

def box27970_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram74_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
def box27970_15_gram74_right : Option (Grid 12) := box27970_15_gram74_rightRows.map Grid.ofRows
theorem box27970_15_gram74_right_eq : splitChild? row27970Orientation.signs box27970_15_gram74_run0 0 0 3 11 (-97309804089542) true = box27970_15_gram74_right := by decide +kernel

def box27970_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram74_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
def box27970_15_gram90_run0 : Option (Grid 12) := box27970_15_gram90_run0Rows.map Grid.ofRows
theorem box27970_15_gram90_run0_eq : (box27970_15_gram74_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_15_gram90_run0 := by decide +kernel

theorem box27970_15_gram90_run : box27970_15_gram74_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_15_gram90_run0 :=
  box27970_15_gram90_run0_eq

def box27970_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram90_run0 0 0 1 11 (92944708016892) false).map Grid.toRows)
def box27970_15_gram90_left : Option (Grid 12) := box27970_15_gram90_leftRows.map Grid.ofRows
theorem box27970_15_gram90_left_eq : splitChild? row27970Orientation.signs box27970_15_gram90_run0 0 0 1 11 (92944708016892) false = box27970_15_gram90_left := by decide +kernel

def box27970_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram90_run0 0 0 1 11 (92944708016892) true).map Grid.toRows)
def box27970_15_gram90_right : Option (Grid 12) := box27970_15_gram90_rightRows.map Grid.ofRows
theorem box27970_15_gram90_right_eq : splitChild? row27970Orientation.signs box27970_15_gram90_run0 0 0 1 11 (92944708016892) true = box27970_15_gram90_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
