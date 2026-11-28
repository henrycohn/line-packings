module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27658_6_start : Option (Grid 12) := box27658_6_startRows.map Grid.ofRows
theorem box27658_6_start_eq : (some (angleStart row27658Pattern row27658Cuts (206004498580110, 206373934487043))) = box27658_6_start := by decide +kernel

def box27658_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_start.bind (run row27658Orientation.signs 8 0xb384b18495637653a152615243909140))).map Grid.toRows)
def box27658_6_gram0_run0 : Option (Grid 12) := box27658_6_gram0_run0Rows.map Grid.ofRows
theorem box27658_6_gram0_run0_eq : (box27658_6_start.bind (run row27658Orientation.signs 8 0xb384b18495637653a152615243909140)) = box27658_6_gram0_run0 := by decide +kernel

theorem box27658_6_gram0_run : box27658_6_start.bind (run row27658Orientation.signs 8 0xb384b18495637653a152615243909140) = box27658_6_gram0_run0 :=
  box27658_6_gram0_run0_eq

def box27658_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_run0 0 0 1 7 (-113219021286511) false).map Grid.toRows)
def box27658_6_gram0_left : Option (Grid 12) := box27658_6_gram0_leftRows.map Grid.ofRows
theorem box27658_6_gram0_left_eq : splitChild? row27658Orientation.signs box27658_6_gram0_run0 0 0 1 7 (-113219021286511) false = box27658_6_gram0_left := by decide +kernel

def box27658_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_run0 0 0 1 7 (-113219021286511) true).map Grid.toRows)
def box27658_6_gram0_right : Option (Grid 12) := box27658_6_gram0_rightRows.map Grid.ofRows
theorem box27658_6_gram0_right_eq : splitChild? row27658Orientation.signs box27658_6_gram0_run0 0 0 1 7 (-113219021286511) true = box27658_6_gram0_right := by decide +kernel

theorem box27658_6_gram1_run : box27658_6_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram0_left

def box27658_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_left 0 0 0 7 (81550258884179) false).map Grid.toRows)
def box27658_6_gram1_left : Option (Grid 12) := box27658_6_gram1_leftRows.map Grid.ofRows
theorem box27658_6_gram1_left_eq : splitChild? row27658Orientation.signs box27658_6_gram0_left 0 0 0 7 (81550258884179) false = box27658_6_gram1_left := by decide +kernel

def box27658_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_left 0 0 0 7 (81550258884179) true).map Grid.toRows)
def box27658_6_gram1_right : Option (Grid 12) := box27658_6_gram1_rightRows.map Grid.ofRows
theorem box27658_6_gram1_right_eq : splitChild? row27658Orientation.signs box27658_6_gram0_left 0 0 0 7 (81550258884179) true = box27658_6_gram1_right := by decide +kernel

def box27658_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram1_left.bind (run row27658Orientation.signs 9 0x321050212130321021303210213032707130))).map Grid.toRows)
def box27658_6_gram2_run0 : Option (Grid 12) := box27658_6_gram2_run0Rows.map Grid.ofRows
theorem box27658_6_gram2_run0_eq : (box27658_6_gram1_left.bind (run row27658Orientation.signs 9 0x321050212130321021303210213032707130)) = box27658_6_gram2_run0 := by decide +kernel

theorem box27658_6_gram2_run : box27658_6_gram1_left.bind (run row27658Orientation.signs 9 0x321050212130321021303210213032707130) = box27658_6_gram2_run0 :=
  box27658_6_gram2_run0_eq

def box27658_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram2_run0 0 0 1 7 (-144996357176364) false).map Grid.toRows)
def box27658_6_gram2_left : Option (Grid 12) := box27658_6_gram2_leftRows.map Grid.ofRows
theorem box27658_6_gram2_left_eq : splitChild? row27658Orientation.signs box27658_6_gram2_run0 0 0 1 7 (-144996357176364) false = box27658_6_gram2_left := by decide +kernel

def box27658_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram2_run0 0 0 1 7 (-144996357176364) true).map Grid.toRows)
def box27658_6_gram2_right : Option (Grid 12) := box27658_6_gram2_rightRows.map Grid.ofRows
theorem box27658_6_gram2_right_eq : splitChild? row27658Orientation.signs box27658_6_gram2_run0 0 0 1 7 (-144996357176364) true = box27658_6_gram2_right := by decide +kernel

def box27658_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram2_right.bind (run row27658Orientation.signs 2 0x95405471))).map Grid.toRows)
def box27658_6_gram4_run0 : Option (Grid 12) := box27658_6_gram4_run0Rows.map Grid.ofRows
theorem box27658_6_gram4_run0_eq : (box27658_6_gram2_right.bind (run row27658Orientation.signs 2 0x95405471)) = box27658_6_gram4_run0 := by decide +kernel

theorem box27658_6_gram4_run : box27658_6_gram2_right.bind (run row27658Orientation.signs 2 0x95405471) = box27658_6_gram4_run0 :=
  box27658_6_gram4_run0_eq

def box27658_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram4_run0 0 0 0 7 (50807183485078) false).map Grid.toRows)
def box27658_6_gram4_left : Option (Grid 12) := box27658_6_gram4_leftRows.map Grid.ofRows
theorem box27658_6_gram4_left_eq : splitChild? row27658Orientation.signs box27658_6_gram4_run0 0 0 0 7 (50807183485078) false = box27658_6_gram4_left := by decide +kernel

def box27658_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram4_run0 0 0 0 7 (50807183485078) true).map Grid.toRows)
def box27658_6_gram4_right : Option (Grid 12) := box27658_6_gram4_rightRows.map Grid.ofRows
theorem box27658_6_gram4_right_eq : splitChild? row27658Orientation.signs box27658_6_gram4_run0 0 0 0 7 (50807183485078) true = box27658_6_gram4_right := by decide +kernel

def box27658_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram4_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_6_gram8_run0 : Option (Grid 12) := box27658_6_gram8_run0Rows.map Grid.ofRows
theorem box27658_6_gram8_run0_eq : (box27658_6_gram4_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_6_gram8_run0 := by decide +kernel

theorem box27658_6_gram8_run : box27658_6_gram4_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_6_gram8_run0 :=
  box27658_6_gram8_run0_eq

def box27658_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram8_run0 0 0 1 7 (-129107689231438) false).map Grid.toRows)
def box27658_6_gram8_left : Option (Grid 12) := box27658_6_gram8_leftRows.map Grid.ofRows
theorem box27658_6_gram8_left_eq : splitChild? row27658Orientation.signs box27658_6_gram8_run0 0 0 1 7 (-129107689231438) false = box27658_6_gram8_left := by decide +kernel

def box27658_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram8_run0 0 0 1 7 (-129107689231438) true).map Grid.toRows)
def box27658_6_gram8_right : Option (Grid 12) := box27658_6_gram8_rightRows.map Grid.ofRows
theorem box27658_6_gram8_right_eq : splitChild? row27658Orientation.signs box27658_6_gram8_run0 0 0 1 7 (-129107689231438) true = box27658_6_gram8_right := by decide +kernel

theorem box27658_6_gram42_run : box27658_6_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram0_right

def box27658_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_right 0 0 0 7 (113065928756824) false).map Grid.toRows)
def box27658_6_gram42_left : Option (Grid 12) := box27658_6_gram42_leftRows.map Grid.ofRows
theorem box27658_6_gram42_left_eq : splitChild? row27658Orientation.signs box27658_6_gram0_right 0 0 0 7 (113065928756824) false = box27658_6_gram42_left := by decide +kernel

def box27658_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram0_right 0 0 0 7 (113065928756824) true).map Grid.toRows)
def box27658_6_gram42_right : Option (Grid 12) := box27658_6_gram42_rightRows.map Grid.ofRows
theorem box27658_6_gram42_right_eq : splitChild? row27658Orientation.signs box27658_6_gram0_right 0 0 0 7 (113065928756824) true = box27658_6_gram42_right := by decide +kernel

theorem box27658_6_gram43_run : box27658_6_gram42_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram42_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram42_left

def box27658_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram42_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
def box27658_6_gram43_left : Option (Grid 12) := box27658_6_gram43_leftRows.map Grid.ofRows
theorem box27658_6_gram43_left_eq : splitChild? row27658Orientation.signs box27658_6_gram42_left 0 0 1 7 (-66641564686245) false = box27658_6_gram43_left := by decide +kernel

def box27658_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram42_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
def box27658_6_gram43_right : Option (Grid 12) := box27658_6_gram43_rightRows.map Grid.ofRows
theorem box27658_6_gram43_right_eq : splitChild? row27658Orientation.signs box27658_6_gram42_left 0 0 1 7 (-66641564686245) true = box27658_6_gram43_right := by decide +kernel

theorem box27658_6_gram44_run : box27658_6_gram43_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram43_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram43_left

def box27658_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram43_left 0 0 0 7 (66565018421401) false).map Grid.toRows)
def box27658_6_gram44_left : Option (Grid 12) := box27658_6_gram44_leftRows.map Grid.ofRows
theorem box27658_6_gram44_left_eq : splitChild? row27658Orientation.signs box27658_6_gram43_left 0 0 0 7 (66565018421401) false = box27658_6_gram44_left := by decide +kernel

def box27658_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram43_left 0 0 0 7 (66565018421401) true).map Grid.toRows)
def box27658_6_gram44_right : Option (Grid 12) := box27658_6_gram44_rightRows.map Grid.ofRows
theorem box27658_6_gram44_right_eq : splitChild? row27658Orientation.signs box27658_6_gram43_left 0 0 0 7 (66565018421401) true = box27658_6_gram44_right := by decide +kernel

theorem box27658_6_gram50_run : box27658_6_gram44_right.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram44_right :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram44_right

def box27658_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram44_right 0 0 1 7 (-89930292986378) false).map Grid.toRows)
def box27658_6_gram50_left : Option (Grid 12) := box27658_6_gram50_leftRows.map Grid.ofRows
theorem box27658_6_gram50_left_eq : splitChild? row27658Orientation.signs box27658_6_gram44_right 0 0 1 7 (-89930292986378) false = box27658_6_gram50_left := by decide +kernel

def box27658_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram44_right 0 0 1 7 (-89930292986378) true).map Grid.toRows)
def box27658_6_gram50_right : Option (Grid 12) := box27658_6_gram50_rightRows.map Grid.ofRows
theorem box27658_6_gram50_right_eq : splitChild? row27658Orientation.signs box27658_6_gram44_right 0 0 1 7 (-89930292986378) true = box27658_6_gram50_right := by decide +kernel

theorem box27658_6_gram51_run : box27658_6_gram50_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram50_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram50_left

def box27658_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram50_left 0 0 0 7 (89815473589112) false).map Grid.toRows)
def box27658_6_gram51_left : Option (Grid 12) := box27658_6_gram51_leftRows.map Grid.ofRows
theorem box27658_6_gram51_left_eq : splitChild? row27658Orientation.signs box27658_6_gram50_left 0 0 0 7 (89815473589112) false = box27658_6_gram51_left := by decide +kernel

def box27658_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram50_left 0 0 0 7 (89815473589112) true).map Grid.toRows)
def box27658_6_gram51_right : Option (Grid 12) := box27658_6_gram51_rightRows.map Grid.ofRows
theorem box27658_6_gram51_right_eq : splitChild? row27658Orientation.signs box27658_6_gram50_left 0 0 0 7 (89815473589112) true = box27658_6_gram51_right := by decide +kernel

def box27658_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram50_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_6_gram92_run0 : Option (Grid 12) := box27658_6_gram92_run0Rows.map Grid.ofRows
theorem box27658_6_gram92_run0_eq : (box27658_6_gram50_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_6_gram92_run0 := by decide +kernel

theorem box27658_6_gram92_run : box27658_6_gram50_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_6_gram92_run0 :=
  box27658_6_gram92_run0_eq

def box27658_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram92_run0 0 0 0 7 (89815473589112) false).map Grid.toRows)
def box27658_6_gram92_left : Option (Grid 12) := box27658_6_gram92_leftRows.map Grid.ofRows
theorem box27658_6_gram92_left_eq : splitChild? row27658Orientation.signs box27658_6_gram92_run0 0 0 0 7 (89815473589112) false = box27658_6_gram92_left := by decide +kernel

def box27658_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram92_run0 0 0 0 7 (89815473589112) true).map Grid.toRows)
def box27658_6_gram92_right : Option (Grid 12) := box27658_6_gram92_rightRows.map Grid.ofRows
theorem box27658_6_gram92_right_eq : splitChild? row27658Orientation.signs box27658_6_gram92_run0 0 0 0 7 (89815473589112) true = box27658_6_gram92_right := by decide +kernel

theorem box27658_6_gram122_run : box27658_6_gram42_right.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram42_right :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram42_right

def box27658_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram42_right 0 0 1 7 (-66641564686245) false).map Grid.toRows)
def box27658_6_gram122_left : Option (Grid 12) := box27658_6_gram122_leftRows.map Grid.ofRows
theorem box27658_6_gram122_left_eq : splitChild? row27658Orientation.signs box27658_6_gram42_right 0 0 1 7 (-66641564686245) false = box27658_6_gram122_left := by decide +kernel

def box27658_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram42_right 0 0 1 7 (-66641564686245) true).map Grid.toRows)
def box27658_6_gram122_right : Option (Grid 12) := box27658_6_gram122_rightRows.map Grid.ofRows
theorem box27658_6_gram122_right_eq : splitChild? row27658Orientation.signs box27658_6_gram42_right 0 0 1 7 (-66641564686245) true = box27658_6_gram122_right := by decide +kernel

def box27658_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram122_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_6_gram123_run0 : Option (Grid 12) := box27658_6_gram123_run0Rows.map Grid.ofRows
theorem box27658_6_gram123_run0_eq : (box27658_6_gram122_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_6_gram123_run0 := by decide +kernel

theorem box27658_6_gram123_run : box27658_6_gram122_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_6_gram123_run0 :=
  box27658_6_gram123_run0_eq

def box27658_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram123_run0 0 0 0 7 (159566839092247) false).map Grid.toRows)
def box27658_6_gram123_left : Option (Grid 12) := box27658_6_gram123_leftRows.map Grid.ofRows
theorem box27658_6_gram123_left_eq : splitChild? row27658Orientation.signs box27658_6_gram123_run0 0 0 0 7 (159566839092247) false = box27658_6_gram123_left := by decide +kernel

def box27658_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram123_run0 0 0 0 7 (159566839092247) true).map Grid.toRows)
def box27658_6_gram123_right : Option (Grid 12) := box27658_6_gram123_rightRows.map Grid.ofRows
theorem box27658_6_gram123_right_eq : splitChild? row27658Orientation.signs box27658_6_gram123_run0 0 0 0 7 (159566839092247) true = box27658_6_gram123_right := by decide +kernel

theorem box27658_6_gram124_run : box27658_6_gram123_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram123_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram123_left

def box27658_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram123_left 0 0 1 7 (-89930292986378) false).map Grid.toRows)
def box27658_6_gram124_left : Option (Grid 12) := box27658_6_gram124_leftRows.map Grid.ofRows
theorem box27658_6_gram124_left_eq : splitChild? row27658Orientation.signs box27658_6_gram123_left 0 0 1 7 (-89930292986378) false = box27658_6_gram124_left := by decide +kernel

def box27658_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram123_left 0 0 1 7 (-89930292986378) true).map Grid.toRows)
def box27658_6_gram124_right : Option (Grid 12) := box27658_6_gram124_rightRows.map Grid.ofRows
theorem box27658_6_gram124_right_eq : splitChild? row27658Orientation.signs box27658_6_gram123_left 0 0 1 7 (-89930292986378) true = box27658_6_gram124_right := by decide +kernel

def box27658_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram124_right.bind (run row27658Orientation.signs 6 0xb38485414350547143715071))).map Grid.toRows)
def box27658_6_gram128_run0 : Option (Grid 12) := box27658_6_gram128_run0Rows.map Grid.ofRows
theorem box27658_6_gram128_run0_eq : (box27658_6_gram124_right.bind (run row27658Orientation.signs 6 0xb38485414350547143715071)) = box27658_6_gram128_run0 := by decide +kernel

theorem box27658_6_gram128_run : box27658_6_gram124_right.bind (run row27658Orientation.signs 6 0xb38485414350547143715071) = box27658_6_gram128_run0 :=
  box27658_6_gram128_run0_eq

def box27658_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram128_run0 0 0 0 7 (136316383924535) false).map Grid.toRows)
def box27658_6_gram128_left : Option (Grid 12) := box27658_6_gram128_leftRows.map Grid.ofRows
theorem box27658_6_gram128_left_eq : splitChild? row27658Orientation.signs box27658_6_gram128_run0 0 0 0 7 (136316383924535) false = box27658_6_gram128_left := by decide +kernel

def box27658_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram128_run0 0 0 0 7 (136316383924535) true).map Grid.toRows)
def box27658_6_gram128_right : Option (Grid 12) := box27658_6_gram128_rightRows.map Grid.ofRows
theorem box27658_6_gram128_right_eq : splitChild? row27658Orientation.signs box27658_6_gram128_run0 0 0 0 7 (136316383924535) true = box27658_6_gram128_right := by decide +kernel

theorem box27658_6_gram129_run : box27658_6_gram128_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram128_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram128_left

def box27658_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram128_left 0 0 1 7 (-78285928836312) false).map Grid.toRows)
def box27658_6_gram129_left : Option (Grid 12) := box27658_6_gram129_leftRows.map Grid.ofRows
theorem box27658_6_gram129_left_eq : splitChild? row27658Orientation.signs box27658_6_gram128_left 0 0 1 7 (-78285928836312) false = box27658_6_gram129_left := by decide +kernel

def box27658_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram128_left 0 0 1 7 (-78285928836312) true).map Grid.toRows)
def box27658_6_gram129_right : Option (Grid 12) := box27658_6_gram129_rightRows.map Grid.ofRows
theorem box27658_6_gram129_right_eq : splitChild? row27658Orientation.signs box27658_6_gram128_left 0 0 1 7 (-78285928836312) true = box27658_6_gram129_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
