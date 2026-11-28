module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_27_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208775267882106, 208959985835573)))).map Grid.toRows)
def box19941_27_start : Option (Grid 12) := box19941_27_startRows.map Grid.ofRows
theorem box19941_27_start_eq : (some (angleStart row19941Pattern row19941Cuts (208775267882106, 208959985835573))) = box19941_27_start := by decide +kernel

def box19941_27_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_start.bind (run row19941Orientation.signs 16 0x2130321021533210215321303210215321303210215343713251753121303210))).map Grid.toRows)
def box19941_27_gram0_run0 : Option (Grid 12) := box19941_27_gram0_run0Rows.map Grid.ofRows
theorem box19941_27_gram0_run0_eq : (box19941_27_start.bind (run row19941Orientation.signs 16 0x2130321021533210215321303210215321303210215343713251753121303210)) = box19941_27_gram0_run0 := by decide +kernel

theorem box19941_27_gram0_run : box19941_27_start.bind (run row19941Orientation.signs 16 0x2130321021533210215321303210215321303210215343713251753121303210) = box19941_27_gram0_run0 :=
  box19941_27_gram0_run0_eq

def box19941_27_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram0_run0 0 0 1 11 (118595035286888) false).map Grid.toRows)
def box19941_27_gram0_left : Option (Grid 12) := box19941_27_gram0_leftRows.map Grid.ofRows
theorem box19941_27_gram0_left_eq : splitChild? row19941Orientation.signs box19941_27_gram0_run0 0 0 1 11 (118595035286888) false = box19941_27_gram0_left := by decide +kernel

def box19941_27_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram0_run0 0 0 1 11 (118595035286888) true).map Grid.toRows)
def box19941_27_gram0_right : Option (Grid 12) := box19941_27_gram0_rightRows.map Grid.ofRows
theorem box19941_27_gram0_right_eq : splitChild? row19941Orientation.signs box19941_27_gram0_run0 0 0 1 11 (118595035286888) true = box19941_27_gram0_right := by decide +kernel

def box19941_27_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram0_left.bind (run row19941Orientation.signs 24 0x657161206153605260325021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_27_gram1_run0 : Option (Grid 12) := box19941_27_gram1_run0Rows.map Grid.ofRows
theorem box19941_27_gram1_run0_eq : (box19941_27_gram0_left.bind (run row19941Orientation.signs 24 0x657161206153605260325021823021303210215321303210215321303210215321303210215321303210215321303210)) = box19941_27_gram1_run0 := by decide +kernel

theorem box19941_27_gram1_run : box19941_27_gram0_left.bind (run row19941Orientation.signs 24 0x657161206153605260325021823021303210215321303210215321303210215321303210215321303210215321303210) = box19941_27_gram1_run0 :=
  box19941_27_gram1_run0_eq

def box19941_27_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_run0 0 0 3 11 (-118595035286889) false).map Grid.toRows)
def box19941_27_gram1_left : Option (Grid 12) := box19941_27_gram1_leftRows.map Grid.ofRows
theorem box19941_27_gram1_left_eq : splitChild? row19941Orientation.signs box19941_27_gram1_run0 0 0 3 11 (-118595035286889) false = box19941_27_gram1_left := by decide +kernel

def box19941_27_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_run0 0 0 3 11 (-118595035286889) true).map Grid.toRows)
def box19941_27_gram1_right : Option (Grid 12) := box19941_27_gram1_rightRows.map Grid.ofRows
theorem box19941_27_gram1_right_eq : splitChild? row19941Orientation.signs box19941_27_gram1_run0 0 0 3 11 (-118595035286889) true = box19941_27_gram1_right := by decide +kernel

theorem box19941_27_gram2_run : box19941_27_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram1_left

def box19941_27_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_left 0 0 4 11 (118595035286888) false).map Grid.toRows)
def box19941_27_gram2_left : Option (Grid 12) := box19941_27_gram2_leftRows.map Grid.ofRows
theorem box19941_27_gram2_left_eq : splitChild? row19941Orientation.signs box19941_27_gram1_left 0 0 4 11 (118595035286888) false = box19941_27_gram2_left := by decide +kernel

def box19941_27_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_left 0 0 4 11 (118595035286888) true).map Grid.toRows)
def box19941_27_gram2_right : Option (Grid 12) := box19941_27_gram2_rightRows.map Grid.ofRows
theorem box19941_27_gram2_right_eq : splitChild? row19941Orientation.signs box19941_27_gram1_left 0 0 4 11 (118595035286888) true = box19941_27_gram2_right := by decide +kernel

theorem box19941_27_gram3_run : box19941_27_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram2_left

def box19941_27_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram2_left 0 0 1 11 (73412560012546) false).map Grid.toRows)
def box19941_27_gram3_left : Option (Grid 12) := box19941_27_gram3_leftRows.map Grid.ofRows
theorem box19941_27_gram3_left_eq : splitChild? row19941Orientation.signs box19941_27_gram2_left 0 0 1 11 (73412560012546) false = box19941_27_gram3_left := by decide +kernel

def box19941_27_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram2_left 0 0 1 11 (73412560012546) true).map Grid.toRows)
def box19941_27_gram3_right : Option (Grid 12) := box19941_27_gram3_rightRows.map Grid.ofRows
theorem box19941_27_gram3_right_eq : splitChild? row19941Orientation.signs box19941_27_gram2_left 0 0 1 11 (73412560012546) true = box19941_27_gram3_right := by decide +kernel

theorem box19941_27_gram4_run : box19941_27_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram3_left

def box19941_27_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram3_left 0 0 3 11 (-163777510561231) false).map Grid.toRows)
def box19941_27_gram4_left : Option (Grid 12) := box19941_27_gram4_leftRows.map Grid.ofRows
theorem box19941_27_gram4_left_eq : splitChild? row19941Orientation.signs box19941_27_gram3_left 0 0 3 11 (-163777510561231) false = box19941_27_gram4_left := by decide +kernel

def box19941_27_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram3_left 0 0 3 11 (-163777510561231) true).map Grid.toRows)
def box19941_27_gram4_right : Option (Grid 12) := box19941_27_gram4_rightRows.map Grid.ofRows
theorem box19941_27_gram4_right_eq : splitChild? row19941Orientation.signs box19941_27_gram3_left 0 0 3 11 (-163777510561231) true = box19941_27_gram4_right := by decide +kernel

theorem box19941_27_gram6_run : box19941_27_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram4_right

def box19941_27_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram4_right 0 0 4 11 (73412560012546) false).map Grid.toRows)
def box19941_27_gram6_left : Option (Grid 12) := box19941_27_gram6_leftRows.map Grid.ofRows
theorem box19941_27_gram6_left_eq : splitChild? row19941Orientation.signs box19941_27_gram4_right 0 0 4 11 (73412560012546) false = box19941_27_gram6_left := by decide +kernel

def box19941_27_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram4_right 0 0 4 11 (73412560012546) true).map Grid.toRows)
def box19941_27_gram6_right : Option (Grid 12) := box19941_27_gram6_rightRows.map Grid.ofRows
theorem box19941_27_gram6_right_eq : splitChild? row19941Orientation.signs box19941_27_gram4_right 0 0 4 11 (73412560012546) true = box19941_27_gram6_right := by decide +kernel

theorem box19941_27_gram7_run : box19941_27_gram6_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram6_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram6_left

def box19941_27_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram6_left 0 0 1 11 (50821322375375) false).map Grid.toRows)
def box19941_27_gram7_left : Option (Grid 12) := box19941_27_gram7_leftRows.map Grid.ofRows
theorem box19941_27_gram7_left_eq : splitChild? row19941Orientation.signs box19941_27_gram6_left 0 0 1 11 (50821322375375) false = box19941_27_gram7_left := by decide +kernel

def box19941_27_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram6_left 0 0 1 11 (50821322375375) true).map Grid.toRows)
def box19941_27_gram7_right : Option (Grid 12) := box19941_27_gram7_rightRows.map Grid.ofRows
theorem box19941_27_gram7_right_eq : splitChild? row19941Orientation.signs box19941_27_gram6_left 0 0 1 11 (50821322375375) true = box19941_27_gram7_right := by decide +kernel

def box19941_27_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_27_gram8_run0 : Option (Grid 12) := box19941_27_gram8_run0Rows.map Grid.ofRows
theorem box19941_27_gram8_run0_eq : (box19941_27_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_27_gram8_run0 := by decide +kernel

theorem box19941_27_gram8_run : box19941_27_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_27_gram8_run0 :=
  box19941_27_gram8_run0_eq

def box19941_27_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram8_run0 0 0 3 11 (-141186272924060) false).map Grid.toRows)
def box19941_27_gram8_left : Option (Grid 12) := box19941_27_gram8_leftRows.map Grid.ofRows
theorem box19941_27_gram8_left_eq : splitChild? row19941Orientation.signs box19941_27_gram8_run0 0 0 3 11 (-141186272924060) false = box19941_27_gram8_left := by decide +kernel

def box19941_27_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram8_run0 0 0 3 11 (-141186272924060) true).map Grid.toRows)
def box19941_27_gram8_right : Option (Grid 12) := box19941_27_gram8_rightRows.map Grid.ofRows
theorem box19941_27_gram8_right_eq : splitChild? row19941Orientation.signs box19941_27_gram8_run0 0 0 3 11 (-141186272924060) true = box19941_27_gram8_right := by decide +kernel

theorem box19941_27_gram16_run : box19941_27_gram8_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram8_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram8_right

def box19941_27_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram8_right 0 0 4 11 (50821322375375) false).map Grid.toRows)
def box19941_27_gram16_left : Option (Grid 12) := box19941_27_gram16_leftRows.map Grid.ofRows
theorem box19941_27_gram16_left_eq : splitChild? row19941Orientation.signs box19941_27_gram8_right 0 0 4 11 (50821322375375) false = box19941_27_gram16_left := by decide +kernel

def box19941_27_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram8_right 0 0 4 11 (50821322375375) true).map Grid.toRows)
def box19941_27_gram16_right : Option (Grid 12) := box19941_27_gram16_rightRows.map Grid.ofRows
theorem box19941_27_gram16_right_eq : splitChild? row19941Orientation.signs box19941_27_gram8_right 0 0 4 11 (50821322375375) true = box19941_27_gram16_right := by decide +kernel

theorem box19941_27_gram49_run : box19941_27_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram7_right

def box19941_27_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram7_right 0 0 3 11 (-141186272924060) false).map Grid.toRows)
def box19941_27_gram49_left : Option (Grid 12) := box19941_27_gram49_leftRows.map Grid.ofRows
theorem box19941_27_gram49_left_eq : splitChild? row19941Orientation.signs box19941_27_gram7_right 0 0 3 11 (-141186272924060) false = box19941_27_gram49_left := by decide +kernel

def box19941_27_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram7_right 0 0 3 11 (-141186272924060) true).map Grid.toRows)
def box19941_27_gram49_right : Option (Grid 12) := box19941_27_gram49_rightRows.map Grid.ofRows
theorem box19941_27_gram49_right_eq : splitChild? row19941Orientation.signs box19941_27_gram7_right 0 0 3 11 (-141186272924060) true = box19941_27_gram49_right := by decide +kernel

theorem box19941_27_gram57_run : box19941_27_gram49_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram49_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram49_right

def box19941_27_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram49_right 0 0 4 11 (50821322375375) false).map Grid.toRows)
def box19941_27_gram57_left : Option (Grid 12) := box19941_27_gram57_leftRows.map Grid.ofRows
theorem box19941_27_gram57_left_eq : splitChild? row19941Orientation.signs box19941_27_gram49_right 0 0 4 11 (50821322375375) false = box19941_27_gram57_left := by decide +kernel

def box19941_27_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram49_right 0 0 4 11 (50821322375375) true).map Grid.toRows)
def box19941_27_gram57_right : Option (Grid 12) := box19941_27_gram57_rightRows.map Grid.ofRows
theorem box19941_27_gram57_right_eq : splitChild? row19941Orientation.signs box19941_27_gram49_right 0 0 4 11 (50821322375375) true = box19941_27_gram57_right := by decide +kernel

theorem box19941_27_gram58_run : box19941_27_gram57_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram57_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram57_left

def box19941_27_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram57_left 0 0 1 11 (62116941193960) false).map Grid.toRows)
def box19941_27_gram58_left : Option (Grid 12) := box19941_27_gram58_leftRows.map Grid.ofRows
theorem box19941_27_gram58_left_eq : splitChild? row19941Orientation.signs box19941_27_gram57_left 0 0 1 11 (62116941193960) false = box19941_27_gram58_left := by decide +kernel

def box19941_27_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram57_left 0 0 1 11 (62116941193960) true).map Grid.toRows)
def box19941_27_gram58_right : Option (Grid 12) := box19941_27_gram58_rightRows.map Grid.ofRows
theorem box19941_27_gram58_right_eq : splitChild? row19941Orientation.signs box19941_27_gram57_left 0 0 1 11 (62116941193960) true = box19941_27_gram58_right := by decide +kernel

theorem box19941_27_gram141_run : box19941_27_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram3_right

def box19941_27_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram3_right 0 0 4 11 (73412560012546) false).map Grid.toRows)
def box19941_27_gram141_left : Option (Grid 12) := box19941_27_gram141_leftRows.map Grid.ofRows
theorem box19941_27_gram141_left_eq : splitChild? row19941Orientation.signs box19941_27_gram3_right 0 0 4 11 (73412560012546) false = box19941_27_gram141_left := by decide +kernel

def box19941_27_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram3_right 0 0 4 11 (73412560012546) true).map Grid.toRows)
def box19941_27_gram141_right : Option (Grid 12) := box19941_27_gram141_rightRows.map Grid.ofRows
theorem box19941_27_gram141_right_eq : splitChild? row19941Orientation.signs box19941_27_gram3_right 0 0 4 11 (73412560012546) true = box19941_27_gram141_right := by decide +kernel

theorem box19941_27_gram197_run : box19941_27_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram1_right

def box19941_27_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_right 0 0 4 11 (118595035286888) false).map Grid.toRows)
def box19941_27_gram197_left : Option (Grid 12) := box19941_27_gram197_leftRows.map Grid.ofRows
theorem box19941_27_gram197_left_eq : splitChild? row19941Orientation.signs box19941_27_gram1_right 0 0 4 11 (118595035286888) false = box19941_27_gram197_left := by decide +kernel

def box19941_27_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram1_right 0 0 4 11 (118595035286888) true).map Grid.toRows)
def box19941_27_gram197_right : Option (Grid 12) := box19941_27_gram197_rightRows.map Grid.ofRows
theorem box19941_27_gram197_right_eq : splitChild? row19941Orientation.signs box19941_27_gram1_right 0 0 4 11 (118595035286888) true = box19941_27_gram197_right := by decide +kernel

theorem box19941_27_gram198_run : box19941_27_gram197_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram197_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram197_left

def box19941_27_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram197_left 0 0 3 11 (-73412560012547) false).map Grid.toRows)
def box19941_27_gram198_left : Option (Grid 12) := box19941_27_gram198_leftRows.map Grid.ofRows
theorem box19941_27_gram198_left_eq : splitChild? row19941Orientation.signs box19941_27_gram197_left 0 0 3 11 (-73412560012547) false = box19941_27_gram198_left := by decide +kernel

def box19941_27_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram197_left 0 0 3 11 (-73412560012547) true).map Grid.toRows)
def box19941_27_gram198_right : Option (Grid 12) := box19941_27_gram198_rightRows.map Grid.ofRows
theorem box19941_27_gram198_right_eq : splitChild? row19941Orientation.signs box19941_27_gram197_left 0 0 3 11 (-73412560012547) true = box19941_27_gram198_right := by decide +kernel

theorem box19941_27_gram199_run : box19941_27_gram198_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram198_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram198_left

def box19941_27_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram198_left 0 0 1 11 (73412560012546) false).map Grid.toRows)
def box19941_27_gram199_left : Option (Grid 12) := box19941_27_gram199_leftRows.map Grid.ofRows
theorem box19941_27_gram199_left_eq : splitChild? row19941Orientation.signs box19941_27_gram198_left 0 0 1 11 (73412560012546) false = box19941_27_gram199_left := by decide +kernel

def box19941_27_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram198_left 0 0 1 11 (73412560012546) true).map Grid.toRows)
def box19941_27_gram199_right : Option (Grid 12) := box19941_27_gram199_rightRows.map Grid.ofRows
theorem box19941_27_gram199_right_eq : splitChild? row19941Orientation.signs box19941_27_gram198_left 0 0 1 11 (73412560012546) true = box19941_27_gram199_right := by decide +kernel

theorem box19941_27_gram247_run : box19941_27_gram199_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram199_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram199_right

def box19941_27_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram199_right 0 0 4 11 (73412560012546) false).map Grid.toRows)
def box19941_27_gram247_left : Option (Grid 12) := box19941_27_gram247_leftRows.map Grid.ofRows
theorem box19941_27_gram247_left_eq : splitChild? row19941Orientation.signs box19941_27_gram199_right 0 0 4 11 (73412560012546) false = box19941_27_gram247_left := by decide +kernel

def box19941_27_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram199_right 0 0 4 11 (73412560012546) true).map Grid.toRows)
def box19941_27_gram247_right : Option (Grid 12) := box19941_27_gram247_rightRows.map Grid.ofRows
theorem box19941_27_gram247_right_eq : splitChild? row19941Orientation.signs box19941_27_gram199_right 0 0 4 11 (73412560012546) true = box19941_27_gram247_right := by decide +kernel

theorem box19941_27_gram248_run : box19941_27_gram247_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram247_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram247_left

def box19941_27_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram247_left 0 0 1 11 (96003797649717) false).map Grid.toRows)
def box19941_27_gram248_left : Option (Grid 12) := box19941_27_gram248_leftRows.map Grid.ofRows
theorem box19941_27_gram248_left_eq : splitChild? row19941Orientation.signs box19941_27_gram247_left 0 0 1 11 (96003797649717) false = box19941_27_gram248_left := by decide +kernel

def box19941_27_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram247_left 0 0 1 11 (96003797649717) true).map Grid.toRows)
def box19941_27_gram248_right : Option (Grid 12) := box19941_27_gram248_rightRows.map Grid.ofRows
theorem box19941_27_gram248_right_eq : splitChild? row19941Orientation.signs box19941_27_gram247_left 0 0 1 11 (96003797649717) true = box19941_27_gram248_right := by decide +kernel

def box19941_27_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram248_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_27_gram249_run0 : Option (Grid 12) := box19941_27_gram249_run0Rows.map Grid.ofRows
theorem box19941_27_gram249_run0_eq : (box19941_27_gram248_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram249_run0 := by decide +kernel

theorem box19941_27_gram249_run : box19941_27_gram248_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram249_run0 :=
  box19941_27_gram249_run0_eq

def box19941_27_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram249_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
def box19941_27_gram249_left : Option (Grid 12) := box19941_27_gram249_leftRows.map Grid.ofRows
theorem box19941_27_gram249_left_eq : splitChild? row19941Orientation.signs box19941_27_gram249_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram249_left := by decide +kernel

def box19941_27_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram249_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
def box19941_27_gram249_right : Option (Grid 12) := box19941_27_gram249_rightRows.map Grid.ofRows
theorem box19941_27_gram249_right_eq : splitChild? row19941Orientation.signs box19941_27_gram249_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram249_right := by decide +kernel

theorem box19941_27_gram250_run : box19941_27_gram249_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram249_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram249_left

def box19941_27_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram249_left 0 0 4 11 (50821322375375) false).map Grid.toRows)
def box19941_27_gram250_left : Option (Grid 12) := box19941_27_gram250_leftRows.map Grid.ofRows
theorem box19941_27_gram250_left_eq : splitChild? row19941Orientation.signs box19941_27_gram249_left 0 0 4 11 (50821322375375) false = box19941_27_gram250_left := by decide +kernel

def box19941_27_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram249_left 0 0 4 11 (50821322375375) true).map Grid.toRows)
def box19941_27_gram250_right : Option (Grid 12) := box19941_27_gram250_rightRows.map Grid.ofRows
theorem box19941_27_gram250_right_eq : splitChild? row19941Orientation.signs box19941_27_gram249_left 0 0 4 11 (50821322375375) true = box19941_27_gram250_right := by decide +kernel

theorem box19941_27_gram266_run : box19941_27_gram250_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram250_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram250_right

def box19941_27_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram250_right 0 0 1 11 (84708178831131) false).map Grid.toRows)
def box19941_27_gram266_left : Option (Grid 12) := box19941_27_gram266_leftRows.map Grid.ofRows
theorem box19941_27_gram266_left_eq : splitChild? row19941Orientation.signs box19941_27_gram250_right 0 0 1 11 (84708178831131) false = box19941_27_gram266_left := by decide +kernel

def box19941_27_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram250_right 0 0 1 11 (84708178831131) true).map Grid.toRows)
def box19941_27_gram266_right : Option (Grid 12) := box19941_27_gram266_rightRows.map Grid.ofRows
theorem box19941_27_gram266_right_eq : splitChild? row19941Orientation.signs box19941_27_gram250_right 0 0 1 11 (84708178831131) true = box19941_27_gram266_right := by decide +kernel

theorem box19941_27_gram321_run : box19941_27_gram247_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram247_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram247_right

def box19941_27_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram247_right 0 0 1 11 (96003797649717) false).map Grid.toRows)
def box19941_27_gram321_left : Option (Grid 12) := box19941_27_gram321_leftRows.map Grid.ofRows
theorem box19941_27_gram321_left_eq : splitChild? row19941Orientation.signs box19941_27_gram247_right 0 0 1 11 (96003797649717) false = box19941_27_gram321_left := by decide +kernel

def box19941_27_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram247_right 0 0 1 11 (96003797649717) true).map Grid.toRows)
def box19941_27_gram321_right : Option (Grid 12) := box19941_27_gram321_rightRows.map Grid.ofRows
theorem box19941_27_gram321_right_eq : splitChild? row19941Orientation.signs box19941_27_gram247_right 0 0 1 11 (96003797649717) true = box19941_27_gram321_right := by decide +kernel

def box19941_27_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram0_right.bind (run row19941Orientation.signs 22 0x6571632061207253615360526032b25150212130421032102153213032102153213032102153213032102153))).map Grid.toRows)
def box19941_27_gram422_run0 : Option (Grid 12) := box19941_27_gram422_run0Rows.map Grid.ofRows
theorem box19941_27_gram422_run0_eq : (box19941_27_gram0_right.bind (run row19941Orientation.signs 22 0x6571632061207253615360526032b25150212130421032102153213032102153213032102153213032102153)) = box19941_27_gram422_run0 := by decide +kernel

theorem box19941_27_gram422_run : box19941_27_gram0_right.bind (run row19941Orientation.signs 22 0x6571632061207253615360526032b25150212130421032102153213032102153213032102153213032102153) = box19941_27_gram422_run0 :=
  box19941_27_gram422_run0_eq

def box19941_27_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_run0 0 0 4 11 (118595035286888) false).map Grid.toRows)
def box19941_27_gram422_left : Option (Grid 12) := box19941_27_gram422_leftRows.map Grid.ofRows
theorem box19941_27_gram422_left_eq : splitChild? row19941Orientation.signs box19941_27_gram422_run0 0 0 4 11 (118595035286888) false = box19941_27_gram422_left := by decide +kernel

def box19941_27_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_run0 0 0 4 11 (118595035286888) true).map Grid.toRows)
def box19941_27_gram422_right : Option (Grid 12) := box19941_27_gram422_rightRows.map Grid.ofRows
theorem box19941_27_gram422_right_eq : splitChild? row19941Orientation.signs box19941_27_gram422_run0 0 0 4 11 (118595035286888) true = box19941_27_gram422_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
