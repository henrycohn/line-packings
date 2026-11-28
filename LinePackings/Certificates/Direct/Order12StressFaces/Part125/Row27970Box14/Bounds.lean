module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27970_14_start : Option (Grid 12) := box27970_14_startRows.map Grid.ofRows
theorem box27970_14_start_eq : (some (angleStart row27970Pattern row27970Cuts (208959985835573, 209329421742506))) = box27970_14_start := by decide +kernel

def box27970_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130321096a5a395b195))).map Grid.toRows)
def box27970_14_gram0_run0 : Option (Grid 12) := box27970_14_gram0_run0Rows.map Grid.ofRows
theorem box27970_14_gram0_run0_eq : (box27970_14_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130321096a5a395b195)) = box27970_14_gram0_run0 := by decide +kernel

theorem box27970_14_gram0_run : box27970_14_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130321096a5a395b195) = box27970_14_gram0_run0 :=
  box27970_14_gram0_run0_eq

def box27970_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram0_run0 0 0 3 11 (-119053892000608) false).map Grid.toRows)
def box27970_14_gram0_left : Option (Grid 12) := box27970_14_gram0_leftRows.map Grid.ofRows
theorem box27970_14_gram0_left_eq : splitChild? row27970Orientation.signs box27970_14_gram0_run0 0 0 3 11 (-119053892000608) false = box27970_14_gram0_left := by decide +kernel

def box27970_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram0_run0 0 0 3 11 (-119053892000608) true).map Grid.toRows)
def box27970_14_gram0_right : Option (Grid 12) := box27970_14_gram0_rightRows.map Grid.ofRows
theorem box27970_14_gram0_right_eq : splitChild? row27970Orientation.signs box27970_14_gram0_run0 0 0 3 11 (-119053892000608) true = box27970_14_gram0_right := by decide +kernel

def box27970_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram0_left.bind (run row27970Orientation.signs 1 0xb183))).map Grid.toRows)
def box27970_14_gram1_run0 : Option (Grid 12) := box27970_14_gram1_run0Rows.map Grid.ofRows
theorem box27970_14_gram1_run0_eq : (box27970_14_gram0_left.bind (run row27970Orientation.signs 1 0xb183)) = box27970_14_gram1_run0 := by decide +kernel

theorem box27970_14_gram1_run : box27970_14_gram0_left.bind (run row27970Orientation.signs 1 0xb183) = box27970_14_gram1_run0 :=
  box27970_14_gram1_run0_eq

def box27970_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram1_run0 0 0 1 11 (80521165599633) false).map Grid.toRows)
def box27970_14_gram1_left : Option (Grid 12) := box27970_14_gram1_leftRows.map Grid.ofRows
theorem box27970_14_gram1_left_eq : splitChild? row27970Orientation.signs box27970_14_gram1_run0 0 0 1 11 (80521165599633) false = box27970_14_gram1_left := by decide +kernel

def box27970_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram1_run0 0 0 1 11 (80521165599633) true).map Grid.toRows)
def box27970_14_gram1_right : Option (Grid 12) := box27970_14_gram1_rightRows.map Grid.ofRows
theorem box27970_14_gram1_right_eq : splitChild? row27970Orientation.signs box27970_14_gram1_run0 0 0 1 11 (80521165599633) true = box27970_14_gram1_right := by decide +kernel

theorem box27970_14_gram2_run : box27970_14_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram1_left

def box27970_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram1_left 0 0 3 11 (-164191656871557) false).map Grid.toRows)
def box27970_14_gram2_left : Option (Grid 12) := box27970_14_gram2_leftRows.map Grid.ofRows
theorem box27970_14_gram2_left_eq : splitChild? row27970Orientation.signs box27970_14_gram1_left 0 0 3 11 (-164191656871557) false = box27970_14_gram2_left := by decide +kernel

def box27970_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram1_left 0 0 3 11 (-164191656871557) true).map Grid.toRows)
def box27970_14_gram2_right : Option (Grid 12) := box27970_14_gram2_rightRows.map Grid.ofRows
theorem box27970_14_gram2_right_eq : splitChild? row27970Orientation.signs box27970_14_gram1_left 0 0 3 11 (-164191656871557) true = box27970_14_gram2_right := by decide +kernel

theorem box27970_14_gram6_run : box27970_14_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram2_right

def box27970_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram2_right 0 0 1 11 (54649763929171) false).map Grid.toRows)
def box27970_14_gram6_left : Option (Grid 12) := box27970_14_gram6_leftRows.map Grid.ofRows
theorem box27970_14_gram6_left_eq : splitChild? row27970Orientation.signs box27970_14_gram2_right 0 0 1 11 (54649763929171) false = box27970_14_gram6_left := by decide +kernel

def box27970_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram2_right 0 0 1 11 (54649763929171) true).map Grid.toRows)
def box27970_14_gram6_right : Option (Grid 12) := box27970_14_gram6_rightRows.map Grid.ofRows
theorem box27970_14_gram6_right_eq : splitChild? row27970Orientation.signs box27970_14_gram2_right 0 0 1 11 (54649763929171) true = box27970_14_gram6_right := by decide +kernel

theorem box27970_14_gram46_run : box27970_14_gram0_right.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram0_right :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram0_right

def box27970_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram0_right 0 0 1 11 (113890835932555) false).map Grid.toRows)
def box27970_14_gram46_left : Option (Grid 12) := box27970_14_gram46_leftRows.map Grid.ofRows
theorem box27970_14_gram46_left_eq : splitChild? row27970Orientation.signs box27970_14_gram0_right 0 0 1 11 (113890835932555) false = box27970_14_gram46_left := by decide +kernel

def box27970_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram0_right 0 0 1 11 (113890835932555) true).map Grid.toRows)
def box27970_14_gram46_right : Option (Grid 12) := box27970_14_gram46_rightRows.map Grid.ofRows
theorem box27970_14_gram46_right_eq : splitChild? row27970Orientation.signs box27970_14_gram0_right 0 0 1 11 (113890835932555) true = box27970_14_gram46_right := by decide +kernel

theorem box27970_14_gram47_run : box27970_14_gram46_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram46_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram46_left

def box27970_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram46_left 0 0 3 11 (-73916127129659) false).map Grid.toRows)
def box27970_14_gram47_left : Option (Grid 12) := box27970_14_gram47_leftRows.map Grid.ofRows
theorem box27970_14_gram47_left_eq : splitChild? row27970Orientation.signs box27970_14_gram46_left 0 0 3 11 (-73916127129659) false = box27970_14_gram47_left := by decide +kernel

def box27970_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram46_left 0 0 3 11 (-73916127129659) true).map Grid.toRows)
def box27970_14_gram47_right : Option (Grid 12) := box27970_14_gram47_rightRows.map Grid.ofRows
theorem box27970_14_gram47_right_eq : splitChild? row27970Orientation.signs box27970_14_gram46_left 0 0 3 11 (-73916127129659) true = box27970_14_gram47_right := by decide +kernel

theorem box27970_14_gram48_run : box27970_14_gram47_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram47_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram47_left

def box27970_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram47_left 0 0 1 11 (71334599095632) false).map Grid.toRows)
def box27970_14_gram48_left : Option (Grid 12) := box27970_14_gram48_leftRows.map Grid.ofRows
theorem box27970_14_gram48_left_eq : splitChild? row27970Orientation.signs box27970_14_gram47_left 0 0 1 11 (71334599095632) false = box27970_14_gram48_left := by decide +kernel

def box27970_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram47_left 0 0 1 11 (71334599095632) true).map Grid.toRows)
def box27970_14_gram48_right : Option (Grid 12) := box27970_14_gram48_rightRows.map Grid.ofRows
theorem box27970_14_gram48_right_eq : splitChild? row27970Orientation.signs box27970_14_gram47_left 0 0 1 11 (71334599095632) true = box27970_14_gram48_right := by decide +kernel

theorem box27970_14_gram49_run : box27970_14_gram48_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram48_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram48_left

def box27970_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram48_left 0 0 3 11 (-96485009565134) false).map Grid.toRows)
def box27970_14_gram49_left : Option (Grid 12) := box27970_14_gram49_leftRows.map Grid.ofRows
theorem box27970_14_gram49_left_eq : splitChild? row27970Orientation.signs box27970_14_gram48_left 0 0 3 11 (-96485009565134) false = box27970_14_gram49_left := by decide +kernel

def box27970_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram48_left 0 0 3 11 (-96485009565134) true).map Grid.toRows)
def box27970_14_gram49_right : Option (Grid 12) := box27970_14_gram49_rightRows.map Grid.ofRows
theorem box27970_14_gram49_right_eq : splitChild? row27970Orientation.signs box27970_14_gram48_left 0 0 3 11 (-96485009565134) true = box27970_14_gram49_right := by decide +kernel

def box27970_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram48_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
def box27970_14_gram80_run0 : Option (Grid 12) := box27970_14_gram80_run0Rows.map Grid.ofRows
theorem box27970_14_gram80_run0_eq : (box27970_14_gram48_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_14_gram80_run0 := by decide +kernel

theorem box27970_14_gram80_run : box27970_14_gram48_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_14_gram80_run0 :=
  box27970_14_gram80_run0_eq

def box27970_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram80_run0 0 0 3 11 (-96485009565134) false).map Grid.toRows)
def box27970_14_gram80_left : Option (Grid 12) := box27970_14_gram80_leftRows.map Grid.ofRows
theorem box27970_14_gram80_left_eq : splitChild? row27970Orientation.signs box27970_14_gram80_run0 0 0 3 11 (-96485009565134) false = box27970_14_gram80_left := by decide +kernel

def box27970_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram80_run0 0 0 3 11 (-96485009565134) true).map Grid.toRows)
def box27970_14_gram80_right : Option (Grid 12) := box27970_14_gram80_rightRows.map Grid.ofRows
theorem box27970_14_gram80_right_eq : splitChild? row27970Orientation.signs box27970_14_gram80_run0 0 0 3 11 (-96485009565134) true = box27970_14_gram80_right := by decide +kernel

theorem box27970_14_gram81_run : box27970_14_gram80_left.bind (run row27970Orientation.signs 0 0x0) = box27970_14_gram80_left :=
  run_from_zero row27970Orientation.signs 0 box27970_14_gram80_left

def box27970_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram80_left 0 0 1 11 (92612717514093) false).map Grid.toRows)
def box27970_14_gram81_left : Option (Grid 12) := box27970_14_gram81_leftRows.map Grid.ofRows
theorem box27970_14_gram81_left_eq : splitChild? row27970Orientation.signs box27970_14_gram80_left 0 0 1 11 (92612717514093) false = box27970_14_gram81_left := by decide +kernel

def box27970_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram80_left 0 0 1 11 (92612717514093) true).map Grid.toRows)
def box27970_14_gram81_right : Option (Grid 12) := box27970_14_gram81_rightRows.map Grid.ofRows
theorem box27970_14_gram81_right_eq : splitChild? row27970Orientation.signs box27970_14_gram80_left 0 0 1 11 (92612717514093) true = box27970_14_gram81_right := by decide +kernel

def box27970_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram80_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
def box27970_14_gram96_run0 : Option (Grid 12) := box27970_14_gram96_run0Rows.map Grid.ofRows
theorem box27970_14_gram96_run0_eq : (box27970_14_gram80_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_14_gram96_run0 := by decide +kernel

theorem box27970_14_gram96_run : box27970_14_gram80_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_14_gram96_run0 :=
  box27970_14_gram96_run0_eq

def box27970_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram96_run0 0 0 1 11 (92612717514093) false).map Grid.toRows)
def box27970_14_gram96_left : Option (Grid 12) := box27970_14_gram96_leftRows.map Grid.ofRows
theorem box27970_14_gram96_left_eq : splitChild? row27970Orientation.signs box27970_14_gram96_run0 0 0 1 11 (92612717514093) false = box27970_14_gram96_left := by decide +kernel

def box27970_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram96_run0 0 0 1 11 (92612717514093) true).map Grid.toRows)
def box27970_14_gram96_right : Option (Grid 12) := box27970_14_gram96_rightRows.map Grid.ofRows
theorem box27970_14_gram96_right_eq : splitChild? row27970Orientation.signs box27970_14_gram96_run0 0 0 1 11 (92612717514093) true = box27970_14_gram96_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
