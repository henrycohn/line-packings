module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27658_4_start : Option (Grid 12) := box27658_4_startRows.map Grid.ofRows
theorem box27658_4_start_eq : (some (angleStart row27658Pattern row27658Cuts (205265626766245, 205635062673177))) = box27658_4_start := by decide +kernel

def box27658_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_start.bind (run row27658Orientation.signs 7 0x50212150b18495637653a1526152))).map Grid.toRows)
def box27658_4_gram0_run0 : Option (Grid 12) := box27658_4_gram0_run0Rows.map Grid.ofRows
theorem box27658_4_gram0_run0_eq : (box27658_4_start.bind (run row27658Orientation.signs 7 0x50212150b18495637653a1526152)) = box27658_4_gram0_run0 := by decide +kernel

theorem box27658_4_gram0_run : box27658_4_start.bind (run row27658Orientation.signs 7 0x50212150b18495637653a1526152) = box27658_4_gram0_run0 :=
  box27658_4_gram0_run0_eq

def box27658_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
def box27658_4_gram0_left : Option (Grid 12) := box27658_4_gram0_leftRows.map Grid.ofRows
theorem box27658_4_gram0_left_eq : splitChild? row27658Orientation.signs box27658_4_gram0_run0 0 0 0 7 (111770001300543) false = box27658_4_gram0_left := by decide +kernel

def box27658_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
def box27658_4_gram0_right : Option (Grid 12) := box27658_4_gram0_rightRows.map Grid.ofRows
theorem box27658_4_gram0_right_eq : splitChild? row27658Orientation.signs box27658_4_gram0_run0 0 0 0 7 (111770001300543) true = box27658_4_gram0_right := by decide +kernel

theorem box27658_4_gram1_run : box27658_4_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram0_left

def box27658_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_left 0 0 1 7 (-103692110081250) false).map Grid.toRows)
def box27658_4_gram1_left : Option (Grid 12) := box27658_4_gram1_leftRows.map Grid.ofRows
theorem box27658_4_gram1_left_eq : splitChild? row27658Orientation.signs box27658_4_gram0_left 0 0 1 7 (-103692110081250) false = box27658_4_gram1_left := by decide +kernel

def box27658_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_left 0 0 1 7 (-103692110081250) true).map Grid.toRows)
def box27658_4_gram1_right : Option (Grid 12) := box27658_4_gram1_rightRows.map Grid.ofRows
theorem box27658_4_gram1_right_eq : splitChild? row27658Orientation.signs box27658_4_gram0_left 0 0 1 7 (-103692110081250) true = box27658_4_gram1_right := by decide +kernel

def box27658_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram1_left.bind (run row27658Orientation.signs 1 0x8271))).map Grid.toRows)
def box27658_4_gram2_run0 : Option (Grid 12) := box27658_4_gram2_run0Rows.map Grid.ofRows
theorem box27658_4_gram2_run0_eq : (box27658_4_gram1_left.bind (run row27658Orientation.signs 1 0x8271)) = box27658_4_gram2_run0 := by decide +kernel

theorem box27658_4_gram2_run : box27658_4_gram1_left.bind (run row27658Orientation.signs 1 0x8271) = box27658_4_gram2_run0 :=
  box27658_4_gram2_run0_eq

def box27658_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram2_run0 0 0 0 7 (64837470614226) false).map Grid.toRows)
def box27658_4_gram2_left : Option (Grid 12) := box27658_4_gram2_leftRows.map Grid.ofRows
theorem box27658_4_gram2_left_eq : splitChild? row27658Orientation.signs box27658_4_gram2_run0 0 0 0 7 (64837470614226) false = box27658_4_gram2_left := by decide +kernel

def box27658_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram2_run0 0 0 0 7 (64837470614226) true).map Grid.toRows)
def box27658_4_gram2_right : Option (Grid 12) := box27658_4_gram2_rightRows.map Grid.ofRows
theorem box27658_4_gram2_right_eq : splitChild? row27658Orientation.signs box27658_4_gram2_run0 0 0 0 7 (64837470614226) true = box27658_4_gram2_right := by decide +kernel

def box27658_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram2_left.bind (run row27658Orientation.signs 13 0x3210507353215021213073203210213032102130321032707130))).map Grid.toRows)
def box27658_4_gram3_run0 : Option (Grid 12) := box27658_4_gram3_run0Rows.map Grid.ofRows
theorem box27658_4_gram3_run0_eq : (box27658_4_gram2_left.bind (run row27658Orientation.signs 13 0x3210507353215021213073203210213032102130321032707130)) = box27658_4_gram3_run0 := by decide +kernel

theorem box27658_4_gram3_run : box27658_4_gram2_left.bind (run row27658Orientation.signs 13 0x3210507353215021213073203210213032102130321032707130) = box27658_4_gram3_run0 :=
  box27658_4_gram3_run0_eq

def box27658_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram3_run0 0 0 1 7 (-139278035364633) false).map Grid.toRows)
def box27658_4_gram3_left : Option (Grid 12) := box27658_4_gram3_leftRows.map Grid.ofRows
theorem box27658_4_gram3_left_eq : splitChild? row27658Orientation.signs box27658_4_gram3_run0 0 0 1 7 (-139278035364633) false = box27658_4_gram3_left := by decide +kernel

def box27658_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram3_run0 0 0 1 7 (-139278035364633) true).map Grid.toRows)
def box27658_4_gram3_right : Option (Grid 12) := box27658_4_gram3_rightRows.map Grid.ofRows
theorem box27658_4_gram3_right_eq : splitChild? row27658Orientation.signs box27658_4_gram3_run0 0 0 1 7 (-139278035364633) true = box27658_4_gram3_right := by decide +kernel

def box27658_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram2_right.bind (run row27658Orientation.signs 3 0x435054717130))).map Grid.toRows)
def box27658_4_gram24_run0 : Option (Grid 12) := box27658_4_gram24_run0Rows.map Grid.ofRows
theorem box27658_4_gram24_run0_eq : (box27658_4_gram2_right.bind (run row27658Orientation.signs 3 0x435054717130)) = box27658_4_gram24_run0 := by decide +kernel

theorem box27658_4_gram24_run : box27658_4_gram2_right.bind (run row27658Orientation.signs 3 0x435054717130) = box27658_4_gram24_run0 :=
  box27658_4_gram24_run0_eq

def box27658_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram24_run0 0 0 1 7 (-127288159026692) false).map Grid.toRows)
def box27658_4_gram24_left : Option (Grid 12) := box27658_4_gram24_leftRows.map Grid.ofRows
theorem box27658_4_gram24_left_eq : splitChild? row27658Orientation.signs box27658_4_gram24_run0 0 0 1 7 (-127288159026692) false = box27658_4_gram24_left := by decide +kernel

def box27658_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram24_run0 0 0 1 7 (-127288159026692) true).map Grid.toRows)
def box27658_4_gram24_right : Option (Grid 12) := box27658_4_gram24_rightRows.map Grid.ofRows
theorem box27658_4_gram24_right_eq : splitChild? row27658Orientation.signs box27658_4_gram24_run0 0 0 1 7 (-127288159026692) true = box27658_4_gram24_right := by decide +kernel

theorem box27658_4_gram30_run : box27658_4_gram24_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram24_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram24_right

def box27658_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram24_right 0 0 0 7 (88303735957384) false).map Grid.toRows)
def box27658_4_gram30_left : Option (Grid 12) := box27658_4_gram30_leftRows.map Grid.ofRows
theorem box27658_4_gram30_left_eq : splitChild? row27658Orientation.signs box27658_4_gram24_right 0 0 0 7 (88303735957384) false = box27658_4_gram30_left := by decide +kernel

def box27658_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram24_right 0 0 0 7 (88303735957384) true).map Grid.toRows)
def box27658_4_gram30_right : Option (Grid 12) := box27658_4_gram30_rightRows.map Grid.ofRows
theorem box27658_4_gram30_right_eq : splitChild? row27658Orientation.signs box27658_4_gram24_right 0 0 0 7 (88303735957384) true = box27658_4_gram30_right := by decide +kernel

theorem box27658_4_gram57_run : box27658_4_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram1_right

def box27658_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram1_right 0 0 0 7 (64837470614226) false).map Grid.toRows)
def box27658_4_gram57_left : Option (Grid 12) := box27658_4_gram57_leftRows.map Grid.ofRows
theorem box27658_4_gram57_left_eq : splitChild? row27658Orientation.signs box27658_4_gram1_right 0 0 0 7 (64837470614226) false = box27658_4_gram57_left := by decide +kernel

def box27658_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram1_right 0 0 0 7 (64837470614226) true).map Grid.toRows)
def box27658_4_gram57_right : Option (Grid 12) := box27658_4_gram57_rightRows.map Grid.ofRows
theorem box27658_4_gram57_right_eq : splitChild? row27658Orientation.signs box27658_4_gram1_right 0 0 0 7 (64837470614226) true = box27658_4_gram57_right := by decide +kernel

theorem box27658_4_gram59_run : box27658_4_gram57_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram57_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram57_right

def box27658_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram57_right 0 0 1 7 (-60798525004580) false).map Grid.toRows)
def box27658_4_gram59_left : Option (Grid 12) := box27658_4_gram59_leftRows.map Grid.ofRows
theorem box27658_4_gram59_left_eq : splitChild? row27658Orientation.signs box27658_4_gram57_right 0 0 1 7 (-60798525004580) false = box27658_4_gram59_left := by decide +kernel

def box27658_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram57_right 0 0 1 7 (-60798525004580) true).map Grid.toRows)
def box27658_4_gram59_right : Option (Grid 12) := box27658_4_gram59_rightRows.map Grid.ofRows
theorem box27658_4_gram59_right_eq : splitChild? row27658Orientation.signs box27658_4_gram57_right 0 0 1 7 (-60798525004580) true = box27658_4_gram59_right := by decide +kernel

def box27658_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram59_left.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_4_gram60_run0 : Option (Grid 12) := box27658_4_gram60_run0Rows.map Grid.ofRows
theorem box27658_4_gram60_run0_eq : (box27658_4_gram59_left.bind (run row27658Orientation.signs 1 0x5471)) = box27658_4_gram60_run0 := by decide +kernel

theorem box27658_4_gram60_run : box27658_4_gram59_left.bind (run row27658Orientation.signs 1 0x5471) = box27658_4_gram60_run0 :=
  box27658_4_gram60_run0_eq

def box27658_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram60_run0 0 0 0 7 (88303735957384) false).map Grid.toRows)
def box27658_4_gram60_left : Option (Grid 12) := box27658_4_gram60_leftRows.map Grid.ofRows
theorem box27658_4_gram60_left_eq : splitChild? row27658Orientation.signs box27658_4_gram60_run0 0 0 0 7 (88303735957384) false = box27658_4_gram60_left := by decide +kernel

def box27658_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram60_run0 0 0 0 7 (88303735957384) true).map Grid.toRows)
def box27658_4_gram60_right : Option (Grid 12) := box27658_4_gram60_rightRows.map Grid.ofRows
theorem box27658_4_gram60_right_eq : splitChild? row27658Orientation.signs box27658_4_gram60_run0 0 0 0 7 (88303735957384) true = box27658_4_gram60_right := by decide +kernel

theorem box27658_4_gram70_run : box27658_4_gram60_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram60_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram60_right

def box27658_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram60_right 0 0 1 7 (-82245317542915) false).map Grid.toRows)
def box27658_4_gram70_left : Option (Grid 12) := box27658_4_gram70_leftRows.map Grid.ofRows
theorem box27658_4_gram70_left_eq : splitChild? row27658Orientation.signs box27658_4_gram60_right 0 0 1 7 (-82245317542915) false = box27658_4_gram70_left := by decide +kernel

def box27658_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram60_right 0 0 1 7 (-82245317542915) true).map Grid.toRows)
def box27658_4_gram70_right : Option (Grid 12) := box27658_4_gram70_rightRows.map Grid.ofRows
theorem box27658_4_gram70_right_eq : splitChild? row27658Orientation.signs box27658_4_gram60_right 0 0 1 7 (-82245317542915) true = box27658_4_gram70_right := by decide +kernel

theorem box27658_4_gram106_run : box27658_4_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram0_right

def box27658_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_right 0 0 1 7 (-77036139078541) false).map Grid.toRows)
def box27658_4_gram106_left : Option (Grid 12) := box27658_4_gram106_leftRows.map Grid.ofRows
theorem box27658_4_gram106_left_eq : splitChild? row27658Orientation.signs box27658_4_gram0_right 0 0 1 7 (-77036139078541) false = box27658_4_gram106_left := by decide +kernel

def box27658_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram0_right 0 0 1 7 (-77036139078541) true).map Grid.toRows)
def box27658_4_gram106_right : Option (Grid 12) := box27658_4_gram106_rightRows.map Grid.ofRows
theorem box27658_4_gram106_right_eq : splitChild? row27658Orientation.signs box27658_4_gram0_right 0 0 1 7 (-77036139078541) true = box27658_4_gram106_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
