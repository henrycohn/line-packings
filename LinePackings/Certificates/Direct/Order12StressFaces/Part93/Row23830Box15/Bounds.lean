module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23830_15_start : Option (Grid 12) := box23830_15_startRows.map Grid.ofRows
theorem box23830_15_start_eq : (some (angleStart row23830Pattern row23830Cuts (209329421742506, 209698857649439))) = box23830_15_start := by decide +kernel

def box23830_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_start.bind (run row23830Orientation.signs 8 0x80515021213032102185439061402130))).map Grid.toRows)
def box23830_15_gram0_run0 : Option (Grid 12) := box23830_15_gram0_run0Rows.map Grid.ofRows
theorem box23830_15_gram0_run0_eq : (box23830_15_start.bind (run row23830Orientation.signs 8 0x80515021213032102185439061402130)) = box23830_15_gram0_run0 := by decide +kernel

theorem box23830_15_gram0_run : box23830_15_start.bind (run row23830Orientation.signs 8 0x80515021213032102185439061402130) = box23830_15_gram0_run0 :=
  box23830_15_gram0_run0_eq

def box23830_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram0_run0 0 0 1 11 (113967486704656) false).map Grid.toRows)
def box23830_15_gram0_left : Option (Grid 12) := box23830_15_gram0_leftRows.map Grid.ofRows
theorem box23830_15_gram0_left_eq : splitChild? row23830Orientation.signs box23830_15_gram0_run0 0 0 1 11 (113967486704656) false = box23830_15_gram0_left := by decide +kernel

def box23830_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram0_run0 0 0 1 11 (113967486704656) true).map Grid.toRows)
def box23830_15_gram0_right : Option (Grid 12) := box23830_15_gram0_rightRows.map Grid.ofRows
theorem box23830_15_gram0_right_eq : splitChild? row23830Orientation.signs box23830_15_gram0_run0 0 0 1 11 (113967486704656) true = box23830_15_gram0_right := by decide +kernel

def box23830_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram0_left.bind (run row23830Orientation.signs 7 0x5021213032102153213032102153))).map Grid.toRows)
def box23830_15_gram1_run0 : Option (Grid 12) := box23830_15_gram1_run0Rows.map Grid.ofRows
theorem box23830_15_gram1_run0_eq : (box23830_15_gram0_left.bind (run row23830Orientation.signs 7 0x5021213032102153213032102153)) = box23830_15_gram1_run0 := by decide +kernel

theorem box23830_15_gram1_run : box23830_15_gram0_left.bind (run row23830Orientation.signs 7 0x5021213032102153213032102153) = box23830_15_gram1_run0 :=
  box23830_15_gram1_run0_eq

def box23830_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram1_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box23830_15_gram1_left : Option (Grid 12) := box23830_15_gram1_leftRows.map Grid.ofRows
theorem box23830_15_gram1_left_eq : splitChild? row23830Orientation.signs box23830_15_gram1_run0 0 0 0 5 (166723579380867) false = box23830_15_gram1_left := by decide +kernel

def box23830_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram1_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box23830_15_gram1_right : Option (Grid 12) := box23830_15_gram1_rightRows.map Grid.ofRows
theorem box23830_15_gram1_right_eq : splitChild? row23830Orientation.signs box23830_15_gram1_run0 0 0 0 5 (166723579380867) true = box23830_15_gram1_right := by decide +kernel

theorem box23830_15_gram3_run : box23830_15_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram1_right

def box23830_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram1_right 0 0 1 11 (71921929329129) false).map Grid.toRows)
def box23830_15_gram3_left : Option (Grid 12) := box23830_15_gram3_leftRows.map Grid.ofRows
theorem box23830_15_gram3_left_eq : splitChild? row23830Orientation.signs box23830_15_gram1_right 0 0 1 11 (71921929329129) false = box23830_15_gram3_left := by decide +kernel

def box23830_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram1_right 0 0 1 11 (71921929329129) true).map Grid.toRows)
def box23830_15_gram3_right : Option (Grid 12) := box23830_15_gram3_rightRows.map Grid.ofRows
theorem box23830_15_gram3_right_eq : splitChild? row23830Orientation.signs box23830_15_gram1_right 0 0 1 11 (71921929329129) true = box23830_15_gram3_right := by decide +kernel

theorem box23830_15_gram5_run : box23830_15_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram3_right

def box23830_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram3_right 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box23830_15_gram5_left : Option (Grid 12) := box23830_15_gram5_leftRows.map Grid.ofRows
theorem box23830_15_gram5_left_eq : splitChild? row23830Orientation.signs box23830_15_gram3_right 0 0 0 5 (188211218515153) false = box23830_15_gram5_left := by decide +kernel

def box23830_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram3_right 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box23830_15_gram5_right : Option (Grid 12) := box23830_15_gram5_rightRows.map Grid.ofRows
theorem box23830_15_gram5_right_eq : splitChild? row23830Orientation.signs box23830_15_gram3_right 0 0 0 5 (188211218515153) true = box23830_15_gram5_right := by decide +kernel

theorem box23830_15_gram6_run : box23830_15_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram5_left

def box23830_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram5_left 0 0 1 11 (92944708016892) false).map Grid.toRows)
def box23830_15_gram6_left : Option (Grid 12) := box23830_15_gram6_leftRows.map Grid.ofRows
theorem box23830_15_gram6_left_eq : splitChild? row23830Orientation.signs box23830_15_gram5_left 0 0 1 11 (92944708016892) false = box23830_15_gram6_left := by decide +kernel

def box23830_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram5_left 0 0 1 11 (92944708016892) true).map Grid.toRows)
def box23830_15_gram6_right : Option (Grid 12) := box23830_15_gram6_rightRows.map Grid.ofRows
theorem box23830_15_gram6_right_eq : splitChild? row23830Orientation.signs box23830_15_gram5_left 0 0 1 11 (92944708016892) true = box23830_15_gram6_right := by decide +kernel

theorem box23830_15_gram53_run : box23830_15_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram5_right

def box23830_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram5_right 0 0 1 11 (92944708016892) false).map Grid.toRows)
def box23830_15_gram53_left : Option (Grid 12) := box23830_15_gram53_leftRows.map Grid.ofRows
theorem box23830_15_gram53_left_eq : splitChild? row23830Orientation.signs box23830_15_gram5_right 0 0 1 11 (92944708016892) false = box23830_15_gram53_left := by decide +kernel

def box23830_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram5_right 0 0 1 11 (92944708016892) true).map Grid.toRows)
def box23830_15_gram53_right : Option (Grid 12) := box23830_15_gram53_rightRows.map Grid.ofRows
theorem box23830_15_gram53_right_eq : splitChild? row23830Orientation.signs box23830_15_gram5_right 0 0 1 11 (92944708016892) true = box23830_15_gram53_right := by decide +kernel

theorem box23830_15_gram54_run : box23830_15_gram53_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram53_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram53_left

def box23830_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram53_left 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box23830_15_gram54_left : Option (Grid 12) := box23830_15_gram54_leftRows.map Grid.ofRows
theorem box23830_15_gram54_left_eq : splitChild? row23830Orientation.signs box23830_15_gram53_left 0 0 0 5 (198955038082296) false = box23830_15_gram54_left := by decide +kernel

def box23830_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram53_left 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box23830_15_gram54_right : Option (Grid 12) := box23830_15_gram54_rightRows.map Grid.ofRows
theorem box23830_15_gram54_right_eq : splitChild? row23830Orientation.signs box23830_15_gram53_left 0 0 0 5 (198955038082296) true = box23830_15_gram54_right := by decide +kernel

def box23830_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram54_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
def box23830_15_gram66_run0 : Option (Grid 12) := box23830_15_gram66_run0Rows.map Grid.ofRows
theorem box23830_15_gram66_run0_eq : (box23830_15_gram54_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_15_gram66_run0 := by decide +kernel

theorem box23830_15_gram66_run : box23830_15_gram54_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_15_gram66_run0 :=
  box23830_15_gram66_run0_eq

def box23830_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram66_run0 0 0 1 11 (82433318673010) false).map Grid.toRows)
def box23830_15_gram66_left : Option (Grid 12) := box23830_15_gram66_leftRows.map Grid.ofRows
theorem box23830_15_gram66_left_eq : splitChild? row23830Orientation.signs box23830_15_gram66_run0 0 0 1 11 (82433318673010) false = box23830_15_gram66_left := by decide +kernel

def box23830_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram66_run0 0 0 1 11 (82433318673010) true).map Grid.toRows)
def box23830_15_gram66_right : Option (Grid 12) := box23830_15_gram66_rightRows.map Grid.ofRows
theorem box23830_15_gram66_right_eq : splitChild? row23830Orientation.signs box23830_15_gram66_run0 0 0 1 11 (82433318673010) true = box23830_15_gram66_right := by decide +kernel

theorem box23830_15_gram81_run : box23830_15_gram53_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram53_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram53_right

def box23830_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram53_right 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box23830_15_gram81_left : Option (Grid 12) := box23830_15_gram81_leftRows.map Grid.ofRows
theorem box23830_15_gram81_left_eq : splitChild? row23830Orientation.signs box23830_15_gram53_right 0 0 0 5 (198955038082296) false = box23830_15_gram81_left := by decide +kernel

def box23830_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram53_right 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box23830_15_gram81_right : Option (Grid 12) := box23830_15_gram81_rightRows.map Grid.ofRows
theorem box23830_15_gram81_right_eq : splitChild? row23830Orientation.signs box23830_15_gram53_right 0 0 0 5 (198955038082296) true = box23830_15_gram81_right := by decide +kernel

def box23830_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram81_right.bind (run row23830Orientation.signs 6 0x802182532153325021505310))).map Grid.toRows)
def box23830_15_gram97_run0 : Option (Grid 12) := box23830_15_gram97_run0Rows.map Grid.ofRows
theorem box23830_15_gram97_run0_eq : (box23830_15_gram81_right.bind (run row23830Orientation.signs 6 0x802182532153325021505310)) = box23830_15_gram97_run0 := by decide +kernel

theorem box23830_15_gram97_run : box23830_15_gram81_right.bind (run row23830Orientation.signs 6 0x802182532153325021505310) = box23830_15_gram97_run0 :=
  box23830_15_gram97_run0_eq

def box23830_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram97_run0 0 0 1 11 (103456097360774) false).map Grid.toRows)
def box23830_15_gram97_left : Option (Grid 12) := box23830_15_gram97_leftRows.map Grid.ofRows
theorem box23830_15_gram97_left_eq : splitChild? row23830Orientation.signs box23830_15_gram97_run0 0 0 1 11 (103456097360774) false = box23830_15_gram97_left := by decide +kernel

def box23830_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram97_run0 0 0 1 11 (103456097360774) true).map Grid.toRows)
def box23830_15_gram97_right : Option (Grid 12) := box23830_15_gram97_rightRows.map Grid.ofRows
theorem box23830_15_gram97_right_eq : splitChild? row23830Orientation.signs box23830_15_gram97_run0 0 0 1 11 (103456097360774) true = box23830_15_gram97_right := by decide +kernel

def box23830_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_15_gram0_right.bind (run row23830Orientation.signs 9 0x50212130321021303210a1b4215398b13210))).map Grid.toRows)
def box23830_15_gram112_run0 : Option (Grid 12) := box23830_15_gram112_run0Rows.map Grid.ofRows
theorem box23830_15_gram112_run0_eq : (box23830_15_gram0_right.bind (run row23830Orientation.signs 9 0x50212130321021303210a1b4215398b13210)) = box23830_15_gram112_run0 := by decide +kernel

theorem box23830_15_gram112_run : box23830_15_gram0_right.bind (run row23830Orientation.signs 9 0x50212130321021303210a1b4215398b13210) = box23830_15_gram112_run0 :=
  box23830_15_gram112_run0_eq

def box23830_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram112_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box23830_15_gram112_left : Option (Grid 12) := box23830_15_gram112_leftRows.map Grid.ofRows
theorem box23830_15_gram112_left_eq : splitChild? row23830Orientation.signs box23830_15_gram112_run0 0 0 0 5 (166723579380867) false = box23830_15_gram112_left := by decide +kernel

def box23830_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram112_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box23830_15_gram112_right : Option (Grid 12) := box23830_15_gram112_rightRows.map Grid.ofRows
theorem box23830_15_gram112_right_eq : splitChild? row23830Orientation.signs box23830_15_gram112_run0 0 0 0 5 (166723579380867) true = box23830_15_gram112_right := by decide +kernel

theorem box23830_15_gram114_run : box23830_15_gram112_right.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram112_right :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram112_right

def box23830_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram112_right 0 0 1 11 (156013044080183) false).map Grid.toRows)
def box23830_15_gram114_left : Option (Grid 12) := box23830_15_gram114_leftRows.map Grid.ofRows
theorem box23830_15_gram114_left_eq : splitChild? row23830Orientation.signs box23830_15_gram112_right 0 0 1 11 (156013044080183) false = box23830_15_gram114_left := by decide +kernel

def box23830_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram112_right 0 0 1 11 (156013044080183) true).map Grid.toRows)
def box23830_15_gram114_right : Option (Grid 12) := box23830_15_gram114_rightRows.map Grid.ofRows
theorem box23830_15_gram114_right_eq : splitChild? row23830Orientation.signs box23830_15_gram112_right 0 0 1 11 (156013044080183) true = box23830_15_gram114_right := by decide +kernel

theorem box23830_15_gram115_run : box23830_15_gram114_left.bind (run row23830Orientation.signs 0 0x0) = box23830_15_gram114_left :=
  run_from_zero row23830Orientation.signs 0 box23830_15_gram114_left

def box23830_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram114_left 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box23830_15_gram115_left : Option (Grid 12) := box23830_15_gram115_leftRows.map Grid.ofRows
theorem box23830_15_gram115_left_eq : splitChild? row23830Orientation.signs box23830_15_gram114_left 0 0 0 5 (188211218515153) false = box23830_15_gram115_left := by decide +kernel

def box23830_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_15_gram114_left 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box23830_15_gram115_right : Option (Grid 12) := box23830_15_gram115_rightRows.map Grid.ofRows
theorem box23830_15_gram115_right_eq : splitChild? row23830Orientation.signs box23830_15_gram114_left 0 0 0 5 (188211218515153) true = box23830_15_gram115_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
