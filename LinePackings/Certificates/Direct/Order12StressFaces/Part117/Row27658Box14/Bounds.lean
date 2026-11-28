module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27658_14_start : Option (Grid 12) := box27658_14_startRows.map Grid.ofRows
theorem box27658_14_start_eq : (some (angleStart row27658Pattern row27658Cuts (208959985835573, 209329421742506))) = box27658_14_start := by decide +kernel

def box27658_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152))).map Grid.toRows)
def box27658_14_gram0_run0 : Option (Grid 12) := box27658_14_gram0_run0Rows.map Grid.ofRows
theorem box27658_14_gram0_run0_eq : (box27658_14_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152)) = box27658_14_gram0_run0 := by decide +kernel

theorem box27658_14_gram0_run : box27658_14_start.bind (run row27658Orientation.signs 4 0xb1847653a1526152) = box27658_14_gram0_run0 :=
  box27658_14_gram0_run0_eq

def box27658_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram0_run0 0 0 1 7 (-114810394951943) false).map Grid.toRows)
def box27658_14_gram0_left : Option (Grid 12) := box27658_14_gram0_leftRows.map Grid.ofRows
theorem box27658_14_gram0_left_eq : splitChild? row27658Orientation.signs box27658_14_gram0_run0 0 0 1 7 (-114810394951943) false = box27658_14_gram0_left := by decide +kernel

def box27658_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram0_run0 0 0 1 7 (-114810394951943) true).map Grid.toRows)
def box27658_14_gram0_right : Option (Grid 12) := box27658_14_gram0_rightRows.map Grid.ofRows
theorem box27658_14_gram0_right_eq : splitChild? row27658Orientation.signs box27658_14_gram0_run0 0 0 1 7 (-114810394951943) true = box27658_14_gram0_right := by decide +kernel

def box27658_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram0_left.bind (run row27658Orientation.signs 11 0x50213210974121303210917371308271327173517041))).map Grid.toRows)
def box27658_14_gram1_run0 : Option (Grid 12) := box27658_14_gram1_run0Rows.map Grid.ofRows
theorem box27658_14_gram1_run0_eq : (box27658_14_gram0_left.bind (run row27658Orientation.signs 11 0x50213210974121303210917371308271327173517041)) = box27658_14_gram1_run0 := by decide +kernel

theorem box27658_14_gram1_run : box27658_14_gram0_left.bind (run row27658Orientation.signs 11 0x50213210974121303210917371308271327173517041) = box27658_14_gram1_run0 :=
  box27658_14_gram1_run0_eq

def box27658_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram1_run0 0 0 0 7 (81053402983910) false).map Grid.toRows)
def box27658_14_gram1_left : Option (Grid 12) := box27658_14_gram1_leftRows.map Grid.ofRows
theorem box27658_14_gram1_left_eq : splitChild? row27658Orientation.signs box27658_14_gram1_run0 0 0 0 7 (81053402983910) false = box27658_14_gram1_left := by decide +kernel

def box27658_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram1_run0 0 0 0 7 (81053402983910) true).map Grid.toRows)
def box27658_14_gram1_right : Option (Grid 12) := box27658_14_gram1_rightRows.map Grid.ofRows
theorem box27658_14_gram1_right_eq : splitChild? row27658Orientation.signs box27658_14_gram1_run0 0 0 0 7 (81053402983910) true = box27658_14_gram1_right := by decide +kernel

def box27658_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram1_left.bind (run row27658Orientation.signs 2 0x95749740))).map Grid.toRows)
def box27658_14_gram2_run0 : Option (Grid 12) := box27658_14_gram2_run0Rows.map Grid.ofRows
theorem box27658_14_gram2_run0_eq : (box27658_14_gram1_left.bind (run row27658Orientation.signs 2 0x95749740)) = box27658_14_gram2_run0 := by decide +kernel

theorem box27658_14_gram2_run : box27658_14_gram1_left.bind (run row27658Orientation.signs 2 0x95749740) = box27658_14_gram2_run0 :=
  box27658_14_gram2_run0_eq

def box27658_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram2_run0 0 0 0 7 (54915882621310) false).map Grid.toRows)
def box27658_14_gram2_left : Option (Grid 12) := box27658_14_gram2_leftRows.map Grid.ofRows
theorem box27658_14_gram2_left_eq : splitChild? row27658Orientation.signs box27658_14_gram2_run0 0 0 0 7 (54915882621310) false = box27658_14_gram2_left := by decide +kernel

def box27658_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram2_run0 0 0 0 7 (54915882621310) true).map Grid.toRows)
def box27658_14_gram2_right : Option (Grid 12) := box27658_14_gram2_rightRows.map Grid.ofRows
theorem box27658_14_gram2_right_eq : splitChild? row27658Orientation.signs box27658_14_gram2_run0 0 0 0 7 (54915882621310) true = box27658_14_gram2_right := by decide +kernel

def box27658_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_14_gram8_run0 : Option (Grid 12) := box27658_14_gram8_run0Rows.map Grid.ofRows
theorem box27658_14_gram8_run0_eq : (box27658_14_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_14_gram8_run0 := by decide +kernel

theorem box27658_14_gram8_run : box27658_14_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_14_gram8_run0 :=
  box27658_14_gram8_run0_eq

def box27658_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram8_run0 0 0 1 7 (-128026980461508) false).map Grid.toRows)
def box27658_14_gram8_left : Option (Grid 12) := box27658_14_gram8_leftRows.map Grid.ofRows
theorem box27658_14_gram8_left_eq : splitChild? row27658Orientation.signs box27658_14_gram8_run0 0 0 1 7 (-128026980461508) false = box27658_14_gram8_left := by decide +kernel

def box27658_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram8_run0 0 0 1 7 (-128026980461508) true).map Grid.toRows)
def box27658_14_gram8_right : Option (Grid 12) := box27658_14_gram8_rightRows.map Grid.ofRows
theorem box27658_14_gram8_right_eq : splitChild? row27658Orientation.signs box27658_14_gram8_run0 0 0 1 7 (-128026980461508) true = box27658_14_gram8_right := by decide +kernel

def box27658_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram8_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_14_gram14_run0 : Option (Grid 12) := box27658_14_gram14_run0Rows.map Grid.ofRows
theorem box27658_14_gram14_run0_eq : (box27658_14_gram8_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_14_gram14_run0 := by decide +kernel

theorem box27658_14_gram14_run : box27658_14_gram8_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_14_gram14_run0 :=
  box27658_14_gram14_run0_eq

def box27658_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram14_run0 0 0 0 7 (67984642802610) false).map Grid.toRows)
def box27658_14_gram14_left : Option (Grid 12) := box27658_14_gram14_leftRows.map Grid.ofRows
theorem box27658_14_gram14_left_eq : splitChild? row27658Orientation.signs box27658_14_gram14_run0 0 0 0 7 (67984642802610) false = box27658_14_gram14_left := by decide +kernel

def box27658_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram14_run0 0 0 0 7 (67984642802610) true).map Grid.toRows)
def box27658_14_gram14_right : Option (Grid 12) := box27658_14_gram14_rightRows.map Grid.ofRows
theorem box27658_14_gram14_right_eq : splitChild? row27658Orientation.signs box27658_14_gram14_run0 0 0 0 7 (67984642802610) true = box27658_14_gram14_right := by decide +kernel

def box27658_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram14_left.bind (run row27658Orientation.signs 9 0x21303210b384435021308073507332707310))).map Grid.toRows)
def box27658_14_gram15_run0 : Option (Grid 12) := box27658_14_gram15_run0Rows.map Grid.ofRows
theorem box27658_14_gram15_run0_eq : (box27658_14_gram14_left.bind (run row27658Orientation.signs 9 0x21303210b384435021308073507332707310)) = box27658_14_gram15_run0 := by decide +kernel

theorem box27658_14_gram15_run : box27658_14_gram14_left.bind (run row27658Orientation.signs 9 0x21303210b384435021308073507332707310) = box27658_14_gram15_run0 :=
  box27658_14_gram15_run0_eq

def box27658_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram15_run0 0 0 1 7 (-121418687706726) false).map Grid.toRows)
def box27658_14_gram15_left : Option (Grid 12) := box27658_14_gram15_leftRows.map Grid.ofRows
theorem box27658_14_gram15_left_eq : splitChild? row27658Orientation.signs box27658_14_gram15_run0 0 0 1 7 (-121418687706726) false = box27658_14_gram15_left := by decide +kernel

def box27658_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram15_run0 0 0 1 7 (-121418687706726) true).map Grid.toRows)
def box27658_14_gram15_right : Option (Grid 12) := box27658_14_gram15_rightRows.map Grid.ofRows
theorem box27658_14_gram15_right_eq : splitChild? row27658Orientation.signs box27658_14_gram15_run0 0 0 1 7 (-121418687706726) true = box27658_14_gram15_right := by decide +kernel

theorem box27658_14_gram40_run : box27658_14_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram0_right

def box27658_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram0_right 0 0 0 7 (113890835932555) false).map Grid.toRows)
def box27658_14_gram40_left : Option (Grid 12) := box27658_14_gram40_leftRows.map Grid.ofRows
theorem box27658_14_gram40_left_eq : splitChild? row27658Orientation.signs box27658_14_gram0_right 0 0 0 7 (113890835932555) false = box27658_14_gram40_left := by decide +kernel

def box27658_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram0_right 0 0 0 7 (113890835932555) true).map Grid.toRows)
def box27658_14_gram40_right : Option (Grid 12) := box27658_14_gram40_rightRows.map Grid.ofRows
theorem box27658_14_gram40_right_eq : splitChild? row27658Orientation.signs box27658_14_gram0_right 0 0 0 7 (113890835932555) true = box27658_14_gram40_right := by decide +kernel

theorem box27658_14_gram41_run : box27658_14_gram40_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram40_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram40_left

def box27658_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram40_left 0 0 1 7 (-71794378605327) false).map Grid.toRows)
def box27658_14_gram41_left : Option (Grid 12) := box27658_14_gram41_leftRows.map Grid.ofRows
theorem box27658_14_gram41_left_eq : splitChild? row27658Orientation.signs box27658_14_gram40_left 0 0 1 7 (-71794378605327) false = box27658_14_gram41_left := by decide +kernel

def box27658_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram40_left 0 0 1 7 (-71794378605327) true).map Grid.toRows)
def box27658_14_gram41_right : Option (Grid 12) := box27658_14_gram41_rightRows.map Grid.ofRows
theorem box27658_14_gram41_right_eq : splitChild? row27658Orientation.signs box27658_14_gram40_left 0 0 1 7 (-71794378605327) true = box27658_14_gram41_right := by decide +kernel

theorem box27658_14_gram42_run : box27658_14_gram41_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram41_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram41_left

def box27658_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram41_left 0 0 0 7 (71334599095632) false).map Grid.toRows)
def box27658_14_gram42_left : Option (Grid 12) := box27658_14_gram42_leftRows.map Grid.ofRows
theorem box27658_14_gram42_left_eq : splitChild? row27658Orientation.signs box27658_14_gram41_left 0 0 0 7 (71334599095632) false = box27658_14_gram42_left := by decide +kernel

def box27658_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram41_left 0 0 0 7 (71334599095632) true).map Grid.toRows)
def box27658_14_gram42_right : Option (Grid 12) := box27658_14_gram42_rightRows.map Grid.ofRows
theorem box27658_14_gram42_right_eq : splitChild? row27658Orientation.signs box27658_14_gram41_left 0 0 0 7 (71334599095632) true = box27658_14_gram42_right := by decide +kernel

def box27658_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram42_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270))).map Grid.toRows)
def box27658_14_gram43_run0 : Option (Grid 12) := box27658_14_gram43_run0Rows.map Grid.ofRows
theorem box27658_14_gram43_run0_eq : (box27658_14_gram42_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270)) = box27658_14_gram43_run0 := by decide +kernel

theorem box27658_14_gram43_run : box27658_14_gram42_left.bind (run row27658Orientation.signs 7 0x3210213032102130321021303270) = box27658_14_gram43_run0 :=
  box27658_14_gram43_run0_eq

def box27658_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram43_run0 0 0 1 7 (-93302386778635) false).map Grid.toRows)
def box27658_14_gram43_left : Option (Grid 12) := box27658_14_gram43_leftRows.map Grid.ofRows
theorem box27658_14_gram43_left_eq : splitChild? row27658Orientation.signs box27658_14_gram43_run0 0 0 1 7 (-93302386778635) false = box27658_14_gram43_left := by decide +kernel

def box27658_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram43_run0 0 0 1 7 (-93302386778635) true).map Grid.toRows)
def box27658_14_gram43_right : Option (Grid 12) := box27658_14_gram43_rightRows.map Grid.ofRows
theorem box27658_14_gram43_right_eq : splitChild? row27658Orientation.signs box27658_14_gram43_run0 0 0 1 7 (-93302386778635) true = box27658_14_gram43_right := by decide +kernel

theorem box27658_14_gram44_run : box27658_14_gram43_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram43_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram43_left

def box27658_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram43_left 0 0 0 7 (50056480677171) false).map Grid.toRows)
def box27658_14_gram44_left : Option (Grid 12) := box27658_14_gram44_leftRows.map Grid.ofRows
theorem box27658_14_gram44_left_eq : splitChild? row27658Orientation.signs box27658_14_gram43_left 0 0 0 7 (50056480677171) false = box27658_14_gram44_left := by decide +kernel

def box27658_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram43_left 0 0 0 7 (50056480677171) true).map Grid.toRows)
def box27658_14_gram44_right : Option (Grid 12) := box27658_14_gram44_rightRows.map Grid.ofRows
theorem box27658_14_gram44_right_eq : splitChild? row27658Orientation.signs box27658_14_gram43_left 0 0 0 7 (50056480677171) true = box27658_14_gram44_right := by decide +kernel

def box27658_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram44_right.bind (run row27658Orientation.signs 5 0x73203210213086533270))).map Grid.toRows)
def box27658_14_gram46_run0 : Option (Grid 12) := box27658_14_gram46_run0Rows.map Grid.ofRows
theorem box27658_14_gram46_run0_eq : (box27658_14_gram44_right.bind (run row27658Orientation.signs 5 0x73203210213086533270)) = box27658_14_gram46_run0 := by decide +kernel

theorem box27658_14_gram46_run : box27658_14_gram44_right.bind (run row27658Orientation.signs 5 0x73203210213086533270) = box27658_14_gram46_run0 :=
  box27658_14_gram46_run0_eq

def box27658_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram46_run0 0 0 1 7 (-104056390865289) false).map Grid.toRows)
def box27658_14_gram46_left : Option (Grid 12) := box27658_14_gram46_leftRows.map Grid.ofRows
theorem box27658_14_gram46_left_eq : splitChild? row27658Orientation.signs box27658_14_gram46_run0 0 0 1 7 (-104056390865289) false = box27658_14_gram46_left := by decide +kernel

def box27658_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram46_run0 0 0 1 7 (-104056390865289) true).map Grid.toRows)
def box27658_14_gram46_right : Option (Grid 12) := box27658_14_gram46_rightRows.map Grid.ofRows
theorem box27658_14_gram46_right_eq : splitChild? row27658Orientation.signs box27658_14_gram46_run0 0 0 1 7 (-104056390865289) true = box27658_14_gram46_right := by decide +kernel

theorem box27658_14_gram58_run : box27658_14_gram42_right.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram42_right :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram42_right

def box27658_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram42_right 0 0 1 7 (-93302386778635) false).map Grid.toRows)
def box27658_14_gram58_left : Option (Grid 12) := box27658_14_gram58_leftRows.map Grid.ofRows
theorem box27658_14_gram58_left_eq : splitChild? row27658Orientation.signs box27658_14_gram42_right 0 0 1 7 (-93302386778635) false = box27658_14_gram58_left := by decide +kernel

def box27658_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram42_right 0 0 1 7 (-93302386778635) true).map Grid.toRows)
def box27658_14_gram58_right : Option (Grid 12) := box27658_14_gram58_rightRows.map Grid.ofRows
theorem box27658_14_gram58_right_eq : splitChild? row27658Orientation.signs box27658_14_gram42_right 0 0 1 7 (-93302386778635) true = box27658_14_gram58_right := by decide +kernel

def box27658_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram58_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_14_gram59_run0 : Option (Grid 12) := box27658_14_gram59_run0Rows.map Grid.ofRows
theorem box27658_14_gram59_run0_eq : (box27658_14_gram58_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_14_gram59_run0 := by decide +kernel

theorem box27658_14_gram59_run : box27658_14_gram58_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_14_gram59_run0 :=
  box27658_14_gram59_run0_eq

def box27658_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram59_run0 0 0 0 7 (92612717514093) false).map Grid.toRows)
def box27658_14_gram59_left : Option (Grid 12) := box27658_14_gram59_leftRows.map Grid.ofRows
theorem box27658_14_gram59_left_eq : splitChild? row27658Orientation.signs box27658_14_gram59_run0 0 0 0 7 (92612717514093) false = box27658_14_gram59_left := by decide +kernel

def box27658_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram59_run0 0 0 0 7 (92612717514093) true).map Grid.toRows)
def box27658_14_gram59_right : Option (Grid 12) := box27658_14_gram59_rightRows.map Grid.ofRows
theorem box27658_14_gram59_right_eq : splitChild? row27658Orientation.signs box27658_14_gram59_run0 0 0 0 7 (92612717514093) true = box27658_14_gram59_right := by decide +kernel

theorem box27658_14_gram60_run : box27658_14_gram59_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram59_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram59_left

def box27658_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram59_left 0 0 1 7 (-104056390865289) false).map Grid.toRows)
def box27658_14_gram60_left : Option (Grid 12) := box27658_14_gram60_leftRows.map Grid.ofRows
theorem box27658_14_gram60_left_eq : splitChild? row27658Orientation.signs box27658_14_gram59_left 0 0 1 7 (-104056390865289) false = box27658_14_gram60_left := by decide +kernel

def box27658_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram59_left 0 0 1 7 (-104056390865289) true).map Grid.toRows)
def box27658_14_gram60_right : Option (Grid 12) := box27658_14_gram60_rightRows.map Grid.ofRows
theorem box27658_14_gram60_right_eq : splitChild? row27658Orientation.signs box27658_14_gram59_left 0 0 1 7 (-104056390865289) true = box27658_14_gram60_right := by decide +kernel

def box27658_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram60_left.bind (run row27658Orientation.signs 3 0x865354718071))).map Grid.toRows)
def box27658_14_gram61_run0 : Option (Grid 12) := box27658_14_gram61_run0Rows.map Grid.ofRows
theorem box27658_14_gram61_run0_eq : (box27658_14_gram60_left.bind (run row27658Orientation.signs 3 0x865354718071)) = box27658_14_gram61_run0 := by decide +kernel

theorem box27658_14_gram61_run : box27658_14_gram60_left.bind (run row27658Orientation.signs 3 0x865354718071) = box27658_14_gram61_run0 :=
  box27658_14_gram61_run0_eq

def box27658_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram61_run0 0 0 0 7 (81973658304862) false).map Grid.toRows)
def box27658_14_gram61_left : Option (Grid 12) := box27658_14_gram61_leftRows.map Grid.ofRows
theorem box27658_14_gram61_left_eq : splitChild? row27658Orientation.signs box27658_14_gram61_run0 0 0 0 7 (81973658304862) false = box27658_14_gram61_left := by decide +kernel

def box27658_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram61_run0 0 0 0 7 (81973658304862) true).map Grid.toRows)
def box27658_14_gram61_right : Option (Grid 12) := box27658_14_gram61_rightRows.map Grid.ofRows
theorem box27658_14_gram61_right_eq : splitChild? row27658Orientation.signs box27658_14_gram61_run0 0 0 0 7 (81973658304862) true = box27658_14_gram61_right := by decide +kernel

def box27658_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram60_right.bind (run row27658Orientation.signs 4 0xb3848653a4515471))).map Grid.toRows)
def box27658_14_gram84_run0 : Option (Grid 12) := box27658_14_gram84_run0Rows.map Grid.ofRows
theorem box27658_14_gram84_run0_eq : (box27658_14_gram60_right.bind (run row27658Orientation.signs 4 0xb3848653a4515471)) = box27658_14_gram84_run0 := by decide +kernel

theorem box27658_14_gram84_run : box27658_14_gram60_right.bind (run row27658Orientation.signs 4 0xb3848653a4515471) = box27658_14_gram84_run0 :=
  box27658_14_gram84_run0_eq

def box27658_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram84_run0 0 0 0 7 (81973658304862) false).map Grid.toRows)
def box27658_14_gram84_left : Option (Grid 12) := box27658_14_gram84_leftRows.map Grid.ofRows
theorem box27658_14_gram84_left_eq : splitChild? row27658Orientation.signs box27658_14_gram84_run0 0 0 0 7 (81973658304862) false = box27658_14_gram84_left := by decide +kernel

def box27658_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram84_run0 0 0 0 7 (81973658304862) true).map Grid.toRows)
def box27658_14_gram84_right : Option (Grid 12) := box27658_14_gram84_rightRows.map Grid.ofRows
theorem box27658_14_gram84_right_eq : splitChild? row27658Orientation.signs box27658_14_gram84_run0 0 0 0 7 (81973658304862) true = box27658_14_gram84_right := by decide +kernel

def box27658_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram58_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_14_gram120_run0 : Option (Grid 12) := box27658_14_gram120_run0Rows.map Grid.ofRows
theorem box27658_14_gram120_run0_eq : (box27658_14_gram58_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_14_gram120_run0 := by decide +kernel

theorem box27658_14_gram120_run : box27658_14_gram58_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_14_gram120_run0 :=
  box27658_14_gram120_run0_eq

def box27658_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram120_run0 0 0 0 7 (92612717514093) false).map Grid.toRows)
def box27658_14_gram120_left : Option (Grid 12) := box27658_14_gram120_leftRows.map Grid.ofRows
theorem box27658_14_gram120_left_eq : splitChild? row27658Orientation.signs box27658_14_gram120_run0 0 0 0 7 (92612717514093) false = box27658_14_gram120_left := by decide +kernel

def box27658_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram120_run0 0 0 0 7 (92612717514093) true).map Grid.toRows)
def box27658_14_gram120_right : Option (Grid 12) := box27658_14_gram120_rightRows.map Grid.ofRows
theorem box27658_14_gram120_right_eq : splitChild? row27658Orientation.signs box27658_14_gram120_run0 0 0 0 7 (92612717514093) true = box27658_14_gram120_right := by decide +kernel

def box27658_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram120_left.bind (run row27658Orientation.signs 8 0xb3844350502121303210213032707310))).map Grid.toRows)
def box27658_14_gram121_run0 : Option (Grid 12) := box27658_14_gram121_run0Rows.map Grid.ofRows
theorem box27658_14_gram121_run0_eq : (box27658_14_gram120_left.bind (run row27658Orientation.signs 8 0xb3844350502121303210213032707310)) = box27658_14_gram121_run0 := by decide +kernel

theorem box27658_14_gram121_run : box27658_14_gram120_left.bind (run row27658Orientation.signs 8 0xb3844350502121303210213032707310) = box27658_14_gram121_run0 :=
  box27658_14_gram121_run0_eq

def box27658_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram121_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
def box27658_14_gram121_left : Option (Grid 12) := box27658_14_gram121_leftRows.map Grid.ofRows
theorem box27658_14_gram121_left_eq : splitChild? row27658Orientation.signs box27658_14_gram121_run0 0 0 1 7 (-82548382691981) false = box27658_14_gram121_left := by decide +kernel

def box27658_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram121_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
def box27658_14_gram121_right : Option (Grid 12) := box27658_14_gram121_rightRows.map Grid.ofRows
theorem box27658_14_gram121_right_eq : splitChild? row27658Orientation.signs box27658_14_gram121_run0 0 0 1 7 (-82548382691981) true = box27658_14_gram121_right := by decide +kernel

def box27658_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram120_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_14_gram142_run0 : Option (Grid 12) := box27658_14_gram142_run0Rows.map Grid.ofRows
theorem box27658_14_gram142_run0_eq : (box27658_14_gram120_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_14_gram142_run0 := by decide +kernel

theorem box27658_14_gram142_run : box27658_14_gram120_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_14_gram142_run0 :=
  box27658_14_gram142_run0_eq

def box27658_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram142_run0 0 0 1 7 (-82548382691981) false).map Grid.toRows)
def box27658_14_gram142_left : Option (Grid 12) := box27658_14_gram142_leftRows.map Grid.ofRows
theorem box27658_14_gram142_left_eq : splitChild? row27658Orientation.signs box27658_14_gram142_run0 0 0 1 7 (-82548382691981) false = box27658_14_gram142_left := by decide +kernel

def box27658_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram142_run0 0 0 1 7 (-82548382691981) true).map Grid.toRows)
def box27658_14_gram142_right : Option (Grid 12) := box27658_14_gram142_rightRows.map Grid.ofRows
theorem box27658_14_gram142_right_eq : splitChild? row27658Orientation.signs box27658_14_gram142_run0 0 0 1 7 (-82548382691981) true = box27658_14_gram142_right := by decide +kernel

def box27658_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram142_left.bind (run row27658Orientation.signs 3 0x435080715071))).map Grid.toRows)
def box27658_14_gram143_run0 : Option (Grid 12) := box27658_14_gram143_run0Rows.map Grid.ofRows
theorem box27658_14_gram143_run0_eq : (box27658_14_gram142_left.bind (run row27658Orientation.signs 3 0x435080715071)) = box27658_14_gram143_run0 := by decide +kernel

theorem box27658_14_gram143_run : box27658_14_gram142_left.bind (run row27658Orientation.signs 3 0x435080715071) = box27658_14_gram143_run0 :=
  box27658_14_gram143_run0_eq

def box27658_14_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram143_run0 0 0 0 7 (103251776723324) false).map Grid.toRows)
def box27658_14_gram143_left : Option (Grid 12) := box27658_14_gram143_leftRows.map Grid.ofRows
theorem box27658_14_gram143_left_eq : splitChild? row27658Orientation.signs box27658_14_gram143_run0 0 0 0 7 (103251776723324) false = box27658_14_gram143_left := by decide +kernel

def box27658_14_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram143_run0 0 0 0 7 (103251776723324) true).map Grid.toRows)
def box27658_14_gram143_right : Option (Grid 12) := box27658_14_gram143_rightRows.map Grid.ofRows
theorem box27658_14_gram143_right_eq : splitChild? row27658Orientation.signs box27658_14_gram143_run0 0 0 0 7 (103251776723324) true = box27658_14_gram143_right := by decide +kernel

theorem box27658_14_gram190_run : box27658_14_gram40_right.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram40_right :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram40_right

def box27658_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram40_right 0 0 1 7 (-71794378605327) false).map Grid.toRows)
def box27658_14_gram190_left : Option (Grid 12) := box27658_14_gram190_leftRows.map Grid.ofRows
theorem box27658_14_gram190_left_eq : splitChild? row27658Orientation.signs box27658_14_gram40_right 0 0 1 7 (-71794378605327) false = box27658_14_gram190_left := by decide +kernel

def box27658_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram40_right 0 0 1 7 (-71794378605327) true).map Grid.toRows)
def box27658_14_gram190_right : Option (Grid 12) := box27658_14_gram190_rightRows.map Grid.ofRows
theorem box27658_14_gram190_right_eq : splitChild? row27658Orientation.signs box27658_14_gram40_right 0 0 1 7 (-71794378605327) true = box27658_14_gram190_right := by decide +kernel

def box27658_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram190_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_14_gram191_run0 : Option (Grid 12) := box27658_14_gram191_run0Rows.map Grid.ofRows
theorem box27658_14_gram191_run0_eq : (box27658_14_gram190_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_14_gram191_run0 := by decide +kernel

theorem box27658_14_gram191_run : box27658_14_gram190_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_14_gram191_run0 :=
  box27658_14_gram191_run0_eq

def box27658_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram191_run0 0 0 0 7 (153921377376810) false).map Grid.toRows)
def box27658_14_gram191_left : Option (Grid 12) := box27658_14_gram191_leftRows.map Grid.ofRows
theorem box27658_14_gram191_left_eq : splitChild? row27658Orientation.signs box27658_14_gram191_run0 0 0 0 7 (153921377376810) false = box27658_14_gram191_left := by decide +kernel

def box27658_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram191_run0 0 0 0 7 (153921377376810) true).map Grid.toRows)
def box27658_14_gram191_right : Option (Grid 12) := box27658_14_gram191_rightRows.map Grid.ofRows
theorem box27658_14_gram191_right_eq : splitChild? row27658Orientation.signs box27658_14_gram191_run0 0 0 0 7 (153921377376810) true = box27658_14_gram191_right := by decide +kernel

theorem box27658_14_gram192_run : box27658_14_gram191_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram191_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram191_left

def box27658_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram191_left 0 0 0 7 (133906106654682) false).map Grid.toRows)
def box27658_14_gram192_left : Option (Grid 12) := box27658_14_gram192_leftRows.map Grid.ofRows
theorem box27658_14_gram192_left_eq : splitChild? row27658Orientation.signs box27658_14_gram191_left 0 0 0 7 (133906106654682) false = box27658_14_gram192_left := by decide +kernel

def box27658_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram191_left 0 0 0 7 (133906106654682) true).map Grid.toRows)
def box27658_14_gram192_right : Option (Grid 12) := box27658_14_gram192_rightRows.map Grid.ofRows
theorem box27658_14_gram192_right_eq : splitChild? row27658Orientation.signs box27658_14_gram191_left 0 0 0 7 (133906106654682) true = box27658_14_gram192_right := by decide +kernel

theorem box27658_14_gram193_run : box27658_14_gram192_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram192_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram192_left

def box27658_14_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram192_left 0 0 1 7 (-87402922536573) false).map Grid.toRows)
def box27658_14_gram193_left : Option (Grid 12) := box27658_14_gram193_leftRows.map Grid.ofRows
theorem box27658_14_gram193_left_eq : splitChild? row27658Orientation.signs box27658_14_gram192_left 0 0 1 7 (-87402922536573) false = box27658_14_gram193_left := by decide +kernel

def box27658_14_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram192_left 0 0 1 7 (-87402922536573) true).map Grid.toRows)
def box27658_14_gram193_right : Option (Grid 12) := box27658_14_gram193_rightRows.map Grid.ofRows
theorem box27658_14_gram193_right_eq : splitChild? row27658Orientation.signs box27658_14_gram192_left 0 0 1 7 (-87402922536573) true = box27658_14_gram193_right := by decide +kernel

def box27658_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_14_gram193_right.bind (run row27658Orientation.signs 5 0x97534350954054715071))).map Grid.toRows)
def box27658_14_gram195_run0 : Option (Grid 12) := box27658_14_gram195_run0Rows.map Grid.ofRows
theorem box27658_14_gram195_run0_eq : (box27658_14_gram193_right.bind (run row27658Orientation.signs 5 0x97534350954054715071)) = box27658_14_gram195_run0 := by decide +kernel

theorem box27658_14_gram195_run : box27658_14_gram193_right.bind (run row27658Orientation.signs 5 0x97534350954054715071) = box27658_14_gram195_run0 :=
  box27658_14_gram195_run0_eq

def box27658_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram195_run0 0 0 0 7 (123898471293618) false).map Grid.toRows)
def box27658_14_gram195_left : Option (Grid 12) := box27658_14_gram195_leftRows.map Grid.ofRows
theorem box27658_14_gram195_left_eq : splitChild? row27658Orientation.signs box27658_14_gram195_run0 0 0 0 7 (123898471293618) false = box27658_14_gram195_left := by decide +kernel

def box27658_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram195_run0 0 0 0 7 (123898471293618) true).map Grid.toRows)
def box27658_14_gram195_right : Option (Grid 12) := box27658_14_gram195_rightRows.map Grid.ofRows
theorem box27658_14_gram195_right_eq : splitChild? row27658Orientation.signs box27658_14_gram195_run0 0 0 0 7 (123898471293618) true = box27658_14_gram195_right := by decide +kernel

theorem box27658_14_gram196_run : box27658_14_gram195_left.bind (run row27658Orientation.signs 0 0x0) = box27658_14_gram195_left :=
  run_from_zero row27658Orientation.signs 0 box27658_14_gram195_left

def box27658_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram195_left 0 0 1 7 (-79598650570950) false).map Grid.toRows)
def box27658_14_gram196_left : Option (Grid 12) := box27658_14_gram196_leftRows.map Grid.ofRows
theorem box27658_14_gram196_left_eq : splitChild? row27658Orientation.signs box27658_14_gram195_left 0 0 1 7 (-79598650570950) false = box27658_14_gram196_left := by decide +kernel

def box27658_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_14_gram195_left 0 0 1 7 (-79598650570950) true).map Grid.toRows)
def box27658_14_gram196_right : Option (Grid 12) := box27658_14_gram196_rightRows.map Grid.ofRows
theorem box27658_14_gram196_right_eq : splitChild? row27658Orientation.signs box27658_14_gram195_left 0 0 1 7 (-79598650570950) true = box27658_14_gram196_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
