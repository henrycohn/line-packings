module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_30_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (209329421742506, 209514139695972)))).map Grid.toRows)
def box19941_30_start : Option (Grid 12) := box19941_30_startRows.map Grid.ofRows
theorem box19941_30_start_eq : (some (angleStart row19941Pattern row19941Cuts (209329421742506, 209514139695972))) = box19941_30_start := by decide +kernel

def box19941_30_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_start.bind (run row19941Orientation.signs 13 0x2130321021533210215321303210215343713251753121303210))).map Grid.toRows)
def box19941_30_gram0_run0 : Option (Grid 12) := box19941_30_gram0_run0Rows.map Grid.ofRows
theorem box19941_30_gram0_run0_eq : (box19941_30_start.bind (run row19941Orientation.signs 13 0x2130321021533210215321303210215343713251753121303210)) = box19941_30_gram0_run0 := by decide +kernel

theorem box19941_30_gram0_run : box19941_30_start.bind (run row19941Orientation.signs 13 0x2130321021533210215321303210215343713251753121303210) = box19941_30_gram0_run0 :=
  box19941_30_gram0_run0_eq

def box19941_30_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram0_run0 0 0 1 11 (119695255824787) false).map Grid.toRows)
def box19941_30_gram0_left : Option (Grid 12) := box19941_30_gram0_leftRows.map Grid.ofRows
theorem box19941_30_gram0_left_eq : splitChild? row19941Orientation.signs box19941_30_gram0_run0 0 0 1 11 (119695255824787) false = box19941_30_gram0_left := by decide +kernel

def box19941_30_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram0_run0 0 0 1 11 (119695255824787) true).map Grid.toRows)
def box19941_30_gram0_right : Option (Grid 12) := box19941_30_gram0_rightRows.map Grid.ofRows
theorem box19941_30_gram0_right_eq : splitChild? row19941Orientation.signs box19941_30_gram0_run0 0 0 1 11 (119695255824787) true = box19941_30_gram0_right := by decide +kernel

def box19941_30_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram0_left.bind (run row19941Orientation.signs 20 0x61206052603250212130321021532130321021532130321021532130321021533210215321303210))).map Grid.toRows)
def box19941_30_gram1_run0 : Option (Grid 12) := box19941_30_gram1_run0Rows.map Grid.ofRows
theorem box19941_30_gram1_run0_eq : (box19941_30_gram0_left.bind (run row19941Orientation.signs 20 0x61206052603250212130321021532130321021532130321021532130321021533210215321303210)) = box19941_30_gram1_run0 := by decide +kernel

theorem box19941_30_gram1_run : box19941_30_gram0_left.bind (run row19941Orientation.signs 20 0x61206052603250212130321021532130321021532130321021532130321021533210215321303210) = box19941_30_gram1_run0 :=
  box19941_30_gram1_run0_eq

def box19941_30_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_run0 0 0 3 11 (-119695255824787) false).map Grid.toRows)
def box19941_30_gram1_left : Option (Grid 12) := box19941_30_gram1_leftRows.map Grid.ofRows
theorem box19941_30_gram1_left_eq : splitChild? row19941Orientation.signs box19941_30_gram1_run0 0 0 3 11 (-119695255824787) false = box19941_30_gram1_left := by decide +kernel

def box19941_30_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_run0 0 0 3 11 (-119695255824787) true).map Grid.toRows)
def box19941_30_gram1_right : Option (Grid 12) := box19941_30_gram1_rightRows.map Grid.ofRows
theorem box19941_30_gram1_right_eq : splitChild? row19941Orientation.signs box19941_30_gram1_run0 0 0 3 11 (-119695255824787) true = box19941_30_gram1_right := by decide +kernel

theorem box19941_30_gram2_run : box19941_30_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram1_left

def box19941_30_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_left 0 0 4 11 (119695255824787) false).map Grid.toRows)
def box19941_30_gram2_left : Option (Grid 12) := box19941_30_gram2_leftRows.map Grid.ofRows
theorem box19941_30_gram2_left_eq : splitChild? row19941Orientation.signs box19941_30_gram1_left 0 0 4 11 (119695255824787) false = box19941_30_gram2_left := by decide +kernel

def box19941_30_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_left 0 0 4 11 (119695255824787) true).map Grid.toRows)
def box19941_30_gram2_right : Option (Grid 12) := box19941_30_gram2_rightRows.map Grid.ofRows
theorem box19941_30_gram2_right_eq : splitChild? row19941Orientation.signs box19941_30_gram1_left 0 0 4 11 (119695255824787) true = box19941_30_gram2_right := by decide +kernel

theorem box19941_30_gram3_run : box19941_30_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram2_left

def box19941_30_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram2_left 0 0 1 11 (74785813889194) false).map Grid.toRows)
def box19941_30_gram3_left : Option (Grid 12) := box19941_30_gram3_leftRows.map Grid.ofRows
theorem box19941_30_gram3_left_eq : splitChild? row19941Orientation.signs box19941_30_gram2_left 0 0 1 11 (74785813889194) false = box19941_30_gram3_left := by decide +kernel

def box19941_30_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram2_left 0 0 1 11 (74785813889194) true).map Grid.toRows)
def box19941_30_gram3_right : Option (Grid 12) := box19941_30_gram3_rightRows.map Grid.ofRows
theorem box19941_30_gram3_right_eq : splitChild? row19941Orientation.signs box19941_30_gram2_left 0 0 1 11 (74785813889194) true = box19941_30_gram3_right := by decide +kernel

theorem box19941_30_gram4_run : box19941_30_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram3_left

def box19941_30_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram3_left 0 0 3 11 (-164604697760380) false).map Grid.toRows)
def box19941_30_gram4_left : Option (Grid 12) := box19941_30_gram4_leftRows.map Grid.ofRows
theorem box19941_30_gram4_left_eq : splitChild? row19941Orientation.signs box19941_30_gram3_left 0 0 3 11 (-164604697760380) false = box19941_30_gram4_left := by decide +kernel

def box19941_30_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram3_left 0 0 3 11 (-164604697760380) true).map Grid.toRows)
def box19941_30_gram4_right : Option (Grid 12) := box19941_30_gram4_rightRows.map Grid.ofRows
theorem box19941_30_gram4_right_eq : splitChild? row19941Orientation.signs box19941_30_gram3_left 0 0 3 11 (-164604697760380) true = box19941_30_gram4_right := by decide +kernel

theorem box19941_30_gram6_run : box19941_30_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram4_right

def box19941_30_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram4_right 0 0 4 11 (74785813889194) false).map Grid.toRows)
def box19941_30_gram6_left : Option (Grid 12) := box19941_30_gram6_leftRows.map Grid.ofRows
theorem box19941_30_gram6_left_eq : splitChild? row19941Orientation.signs box19941_30_gram4_right 0 0 4 11 (74785813889194) false = box19941_30_gram6_left := by decide +kernel

def box19941_30_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram4_right 0 0 4 11 (74785813889194) true).map Grid.toRows)
def box19941_30_gram6_right : Option (Grid 12) := box19941_30_gram6_rightRows.map Grid.ofRows
theorem box19941_30_gram6_right_eq : splitChild? row19941Orientation.signs box19941_30_gram4_right 0 0 4 11 (74785813889194) true = box19941_30_gram6_right := by decide +kernel

theorem box19941_30_gram7_run : box19941_30_gram6_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram6_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram6_left

def box19941_30_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram6_left 0 0 3 11 (-142149976792584) false).map Grid.toRows)
def box19941_30_gram7_left : Option (Grid 12) := box19941_30_gram7_leftRows.map Grid.ofRows
theorem box19941_30_gram7_left_eq : splitChild? row19941Orientation.signs box19941_30_gram6_left 0 0 3 11 (-142149976792584) false = box19941_30_gram7_left := by decide +kernel

def box19941_30_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram6_left 0 0 3 11 (-142149976792584) true).map Grid.toRows)
def box19941_30_gram7_right : Option (Grid 12) := box19941_30_gram7_rightRows.map Grid.ofRows
theorem box19941_30_gram7_right_eq : splitChild? row19941Orientation.signs box19941_30_gram6_left 0 0 3 11 (-142149976792584) true = box19941_30_gram7_right := by decide +kernel

theorem box19941_30_gram17_run : box19941_30_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram7_right

def box19941_30_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram7_right 0 0 1 11 (52331092921398) false).map Grid.toRows)
def box19941_30_gram17_left : Option (Grid 12) := box19941_30_gram17_leftRows.map Grid.ofRows
theorem box19941_30_gram17_left_eq : splitChild? row19941Orientation.signs box19941_30_gram7_right 0 0 1 11 (52331092921398) false = box19941_30_gram17_left := by decide +kernel

def box19941_30_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram7_right 0 0 1 11 (52331092921398) true).map Grid.toRows)
def box19941_30_gram17_right : Option (Grid 12) := box19941_30_gram17_rightRows.map Grid.ofRows
theorem box19941_30_gram17_right_eq : splitChild? row19941Orientation.signs box19941_30_gram7_right 0 0 1 11 (52331092921398) true = box19941_30_gram17_right := by decide +kernel

def box19941_30_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251))).map Grid.toRows)
def box19941_30_gram18_run0 : Option (Grid 12) := box19941_30_gram18_run0Rows.map Grid.ofRows
theorem box19941_30_gram18_run0_eq : (box19941_30_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251)) = box19941_30_gram18_run0 := by decide +kernel

theorem box19941_30_gram18_run : box19941_30_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251) = box19941_30_gram18_run0 :=
  box19941_30_gram18_run0_eq

def box19941_30_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram18_run0 0 0 4 11 (52331092921398) false).map Grid.toRows)
def box19941_30_gram18_left : Option (Grid 12) := box19941_30_gram18_leftRows.map Grid.ofRows
theorem box19941_30_gram18_left_eq : splitChild? row19941Orientation.signs box19941_30_gram18_run0 0 0 4 11 (52331092921398) false = box19941_30_gram18_left := by decide +kernel

def box19941_30_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram18_run0 0 0 4 11 (52331092921398) true).map Grid.toRows)
def box19941_30_gram18_right : Option (Grid 12) := box19941_30_gram18_rightRows.map Grid.ofRows
theorem box19941_30_gram18_right_eq : splitChild? row19941Orientation.signs box19941_30_gram18_run0 0 0 4 11 (52331092921398) true = box19941_30_gram18_right := by decide +kernel

def box19941_30_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram18_right.bind (run row19941Orientation.signs 1 0x42b5))).map Grid.toRows)
def box19941_30_gram38_run0 : Option (Grid 12) := box19941_30_gram38_run0Rows.map Grid.ofRows
theorem box19941_30_gram38_run0_eq : (box19941_30_gram18_right.bind (run row19941Orientation.signs 1 0x42b5)) = box19941_30_gram38_run0 := by decide +kernel

theorem box19941_30_gram38_run : box19941_30_gram18_right.bind (run row19941Orientation.signs 1 0x42b5) = box19941_30_gram38_run0 :=
  box19941_30_gram38_run0_eq

def box19941_30_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram38_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
def box19941_30_gram38_left : Option (Grid 12) := box19941_30_gram38_leftRows.map Grid.ofRows
theorem box19941_30_gram38_left_eq : splitChild? row19941Orientation.signs box19941_30_gram38_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram38_left := by decide +kernel

def box19941_30_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram38_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
def box19941_30_gram38_right : Option (Grid 12) := box19941_30_gram38_rightRows.map Grid.ofRows
theorem box19941_30_gram38_right_eq : splitChild? row19941Orientation.signs box19941_30_gram38_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram38_right := by decide +kernel

theorem box19941_30_gram65_run : box19941_30_gram17_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram17_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram17_right

def box19941_30_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram17_right 0 0 4 11 (52331092921398) false).map Grid.toRows)
def box19941_30_gram65_left : Option (Grid 12) := box19941_30_gram65_leftRows.map Grid.ofRows
theorem box19941_30_gram65_left_eq : splitChild? row19941Orientation.signs box19941_30_gram17_right 0 0 4 11 (52331092921398) false = box19941_30_gram65_left := by decide +kernel

def box19941_30_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram17_right 0 0 4 11 (52331092921398) true).map Grid.toRows)
def box19941_30_gram65_right : Option (Grid 12) := box19941_30_gram65_rightRows.map Grid.ofRows
theorem box19941_30_gram65_right_eq : splitChild? row19941Orientation.signs box19941_30_gram17_right 0 0 4 11 (52331092921398) true = box19941_30_gram65_right := by decide +kernel

def box19941_30_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram65_left.bind (run row19941Orientation.signs 1 0xa9b4))).map Grid.toRows)
def box19941_30_gram66_run0 : Option (Grid 12) := box19941_30_gram66_run0Rows.map Grid.ofRows
theorem box19941_30_gram66_run0_eq : (box19941_30_gram65_left.bind (run row19941Orientation.signs 1 0xa9b4)) = box19941_30_gram66_run0 := by decide +kernel

theorem box19941_30_gram66_run : box19941_30_gram65_left.bind (run row19941Orientation.signs 1 0xa9b4) = box19941_30_gram66_run0 :=
  box19941_30_gram66_run0_eq

def box19941_30_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram66_run0 0 0 3 11 (-130922616308686) false).map Grid.toRows)
def box19941_30_gram66_left : Option (Grid 12) := box19941_30_gram66_leftRows.map Grid.ofRows
theorem box19941_30_gram66_left_eq : splitChild? row19941Orientation.signs box19941_30_gram66_run0 0 0 3 11 (-130922616308686) false = box19941_30_gram66_left := by decide +kernel

def box19941_30_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram66_run0 0 0 3 11 (-130922616308686) true).map Grid.toRows)
def box19941_30_gram66_right : Option (Grid 12) := box19941_30_gram66_rightRows.map Grid.ofRows
theorem box19941_30_gram66_right_eq : splitChild? row19941Orientation.signs box19941_30_gram66_run0 0 0 3 11 (-130922616308686) true = box19941_30_gram66_right := by decide +kernel

def box19941_30_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram66_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
def box19941_30_gram80_run0 : Option (Grid 12) := box19941_30_gram80_run0Rows.map Grid.ofRows
theorem box19941_30_gram80_run0_eq : (box19941_30_gram66_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_30_gram80_run0 := by decide +kernel

theorem box19941_30_gram80_run : box19941_30_gram66_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_30_gram80_run0 :=
  box19941_30_gram80_run0_eq

def box19941_30_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram80_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
def box19941_30_gram80_left : Option (Grid 12) := box19941_30_gram80_leftRows.map Grid.ofRows
theorem box19941_30_gram80_left_eq : splitChild? row19941Orientation.signs box19941_30_gram80_run0 0 0 1 11 (63558453405296) false = box19941_30_gram80_left := by decide +kernel

def box19941_30_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram80_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
def box19941_30_gram80_right : Option (Grid 12) := box19941_30_gram80_rightRows.map Grid.ofRows
theorem box19941_30_gram80_right_eq : splitChild? row19941Orientation.signs box19941_30_gram80_run0 0 0 1 11 (63558453405296) true = box19941_30_gram80_right := by decide +kernel

theorem box19941_30_gram103_run : box19941_30_gram65_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram65_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram65_right

def box19941_30_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram65_right 0 0 3 11 (-130922616308686) false).map Grid.toRows)
def box19941_30_gram103_left : Option (Grid 12) := box19941_30_gram103_leftRows.map Grid.ofRows
theorem box19941_30_gram103_left_eq : splitChild? row19941Orientation.signs box19941_30_gram65_right 0 0 3 11 (-130922616308686) false = box19941_30_gram103_left := by decide +kernel

def box19941_30_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram65_right 0 0 3 11 (-130922616308686) true).map Grid.toRows)
def box19941_30_gram103_right : Option (Grid 12) := box19941_30_gram103_rightRows.map Grid.ofRows
theorem box19941_30_gram103_right_eq : splitChild? row19941Orientation.signs box19941_30_gram65_right 0 0 3 11 (-130922616308686) true = box19941_30_gram103_right := by decide +kernel

def box19941_30_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram103_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
def box19941_30_gram115_run0 : Option (Grid 12) := box19941_30_gram115_run0Rows.map Grid.ofRows
theorem box19941_30_gram115_run0_eq : (box19941_30_gram103_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_30_gram115_run0 := by decide +kernel

theorem box19941_30_gram115_run : box19941_30_gram103_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_30_gram115_run0 :=
  box19941_30_gram115_run0_eq

def box19941_30_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram115_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
def box19941_30_gram115_left : Option (Grid 12) := box19941_30_gram115_leftRows.map Grid.ofRows
theorem box19941_30_gram115_left_eq : splitChild? row19941Orientation.signs box19941_30_gram115_run0 0 0 1 11 (63558453405296) false = box19941_30_gram115_left := by decide +kernel

def box19941_30_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram115_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
def box19941_30_gram115_right : Option (Grid 12) := box19941_30_gram115_rightRows.map Grid.ofRows
theorem box19941_30_gram115_right_eq : splitChild? row19941Orientation.signs box19941_30_gram115_run0 0 0 1 11 (63558453405296) true = box19941_30_gram115_right := by decide +kernel

theorem box19941_30_gram215_run : box19941_30_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram1_right

def box19941_30_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_right 0 0 4 11 (119695255824787) false).map Grid.toRows)
def box19941_30_gram215_left : Option (Grid 12) := box19941_30_gram215_leftRows.map Grid.ofRows
theorem box19941_30_gram215_left_eq : splitChild? row19941Orientation.signs box19941_30_gram1_right 0 0 4 11 (119695255824787) false = box19941_30_gram215_left := by decide +kernel

def box19941_30_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram1_right 0 0 4 11 (119695255824787) true).map Grid.toRows)
def box19941_30_gram215_right : Option (Grid 12) := box19941_30_gram215_rightRows.map Grid.ofRows
theorem box19941_30_gram215_right_eq : splitChild? row19941Orientation.signs box19941_30_gram1_right 0 0 4 11 (119695255824787) true = box19941_30_gram215_right := by decide +kernel

theorem box19941_30_gram216_run : box19941_30_gram215_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram215_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram215_left

def box19941_30_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram215_left 0 0 1 11 (74785813889194) false).map Grid.toRows)
def box19941_30_gram216_left : Option (Grid 12) := box19941_30_gram216_leftRows.map Grid.ofRows
theorem box19941_30_gram216_left_eq : splitChild? row19941Orientation.signs box19941_30_gram215_left 0 0 1 11 (74785813889194) false = box19941_30_gram216_left := by decide +kernel

def box19941_30_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram215_left 0 0 1 11 (74785813889194) true).map Grid.toRows)
def box19941_30_gram216_right : Option (Grid 12) := box19941_30_gram216_rightRows.map Grid.ofRows
theorem box19941_30_gram216_right_eq : splitChild? row19941Orientation.signs box19941_30_gram215_left 0 0 1 11 (74785813889194) true = box19941_30_gram216_right := by decide +kernel

theorem box19941_30_gram217_run : box19941_30_gram216_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram216_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram216_left

def box19941_30_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram216_left 0 0 3 11 (-74785813889195) false).map Grid.toRows)
def box19941_30_gram217_left : Option (Grid 12) := box19941_30_gram217_leftRows.map Grid.ofRows
theorem box19941_30_gram217_left_eq : splitChild? row19941Orientation.signs box19941_30_gram216_left 0 0 3 11 (-74785813889195) false = box19941_30_gram217_left := by decide +kernel

def box19941_30_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram216_left 0 0 3 11 (-74785813889195) true).map Grid.toRows)
def box19941_30_gram217_right : Option (Grid 12) := box19941_30_gram217_rightRows.map Grid.ofRows
theorem box19941_30_gram217_right_eq : splitChild? row19941Orientation.signs box19941_30_gram216_left 0 0 3 11 (-74785813889195) true = box19941_30_gram217_right := by decide +kernel

theorem box19941_30_gram218_run : box19941_30_gram217_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram217_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram217_left

def box19941_30_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram217_left 0 0 4 11 (74785813889194) false).map Grid.toRows)
def box19941_30_gram218_left : Option (Grid 12) := box19941_30_gram218_leftRows.map Grid.ofRows
theorem box19941_30_gram218_left_eq : splitChild? row19941Orientation.signs box19941_30_gram217_left 0 0 4 11 (74785813889194) false = box19941_30_gram218_left := by decide +kernel

def box19941_30_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram217_left 0 0 4 11 (74785813889194) true).map Grid.toRows)
def box19941_30_gram218_right : Option (Grid 12) := box19941_30_gram218_rightRows.map Grid.ofRows
theorem box19941_30_gram218_right_eq : splitChild? row19941Orientation.signs box19941_30_gram217_left 0 0 4 11 (74785813889194) true = box19941_30_gram218_right := by decide +kernel

def box19941_30_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram216_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_30_gram304_run0 : Option (Grid 12) := box19941_30_gram304_run0Rows.map Grid.ofRows
theorem box19941_30_gram304_run0_eq : (box19941_30_gram216_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram304_run0 := by decide +kernel

theorem box19941_30_gram304_run : box19941_30_gram216_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram304_run0 :=
  box19941_30_gram304_run0_eq

def box19941_30_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram304_run0 0 0 3 11 (-74785813889195) false).map Grid.toRows)
def box19941_30_gram304_left : Option (Grid 12) := box19941_30_gram304_leftRows.map Grid.ofRows
theorem box19941_30_gram304_left_eq : splitChild? row19941Orientation.signs box19941_30_gram304_run0 0 0 3 11 (-74785813889195) false = box19941_30_gram304_left := by decide +kernel

def box19941_30_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram304_run0 0 0 3 11 (-74785813889195) true).map Grid.toRows)
def box19941_30_gram304_right : Option (Grid 12) := box19941_30_gram304_rightRows.map Grid.ofRows
theorem box19941_30_gram304_right_eq : splitChild? row19941Orientation.signs box19941_30_gram304_run0 0 0 3 11 (-74785813889195) true = box19941_30_gram304_right := by decide +kernel

theorem box19941_30_gram305_run : box19941_30_gram304_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram304_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram304_left

def box19941_30_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram304_left 0 0 4 11 (74785813889194) false).map Grid.toRows)
def box19941_30_gram305_left : Option (Grid 12) := box19941_30_gram305_leftRows.map Grid.ofRows
theorem box19941_30_gram305_left_eq : splitChild? row19941Orientation.signs box19941_30_gram304_left 0 0 4 11 (74785813889194) false = box19941_30_gram305_left := by decide +kernel

def box19941_30_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram304_left 0 0 4 11 (74785813889194) true).map Grid.toRows)
def box19941_30_gram305_right : Option (Grid 12) := box19941_30_gram305_rightRows.map Grid.ofRows
theorem box19941_30_gram305_right_eq : splitChild? row19941Orientation.signs box19941_30_gram304_left 0 0 4 11 (74785813889194) true = box19941_30_gram305_right := by decide +kernel

theorem box19941_30_gram306_run : box19941_30_gram305_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram305_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram305_left

def box19941_30_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram305_left 0 0 1 11 (97240534856990) false).map Grid.toRows)
def box19941_30_gram306_left : Option (Grid 12) := box19941_30_gram306_leftRows.map Grid.ofRows
theorem box19941_30_gram306_left_eq : splitChild? row19941Orientation.signs box19941_30_gram305_left 0 0 1 11 (97240534856990) false = box19941_30_gram306_left := by decide +kernel

def box19941_30_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram305_left 0 0 1 11 (97240534856990) true).map Grid.toRows)
def box19941_30_gram306_right : Option (Grid 12) := box19941_30_gram306_rightRows.map Grid.ofRows
theorem box19941_30_gram306_right_eq : splitChild? row19941Orientation.signs box19941_30_gram305_left 0 0 1 11 (97240534856990) true = box19941_30_gram306_right := by decide +kernel

def box19941_30_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram306_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_30_gram307_run0 : Option (Grid 12) := box19941_30_gram307_run0Rows.map Grid.ofRows
theorem box19941_30_gram307_run0_eq : (box19941_30_gram306_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram307_run0 := by decide +kernel

theorem box19941_30_gram307_run : box19941_30_gram306_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram307_run0 :=
  box19941_30_gram307_run0_eq

def box19941_30_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
def box19941_30_gram307_left : Option (Grid 12) := box19941_30_gram307_leftRows.map Grid.ofRows
theorem box19941_30_gram307_left_eq : splitChild? row19941Orientation.signs box19941_30_gram307_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram307_left := by decide +kernel

def box19941_30_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
def box19941_30_gram307_right : Option (Grid 12) := box19941_30_gram307_rightRows.map Grid.ofRows
theorem box19941_30_gram307_right_eq : splitChild? row19941Orientation.signs box19941_30_gram307_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram307_right := by decide +kernel

theorem box19941_30_gram308_run : box19941_30_gram307_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram307_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram307_left

def box19941_30_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_left 0 0 4 11 (52331092921398) false).map Grid.toRows)
def box19941_30_gram308_left : Option (Grid 12) := box19941_30_gram308_leftRows.map Grid.ofRows
theorem box19941_30_gram308_left_eq : splitChild? row19941Orientation.signs box19941_30_gram307_left 0 0 4 11 (52331092921398) false = box19941_30_gram308_left := by decide +kernel

def box19941_30_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram307_left 0 0 4 11 (52331092921398) true).map Grid.toRows)
def box19941_30_gram308_right : Option (Grid 12) := box19941_30_gram308_rightRows.map Grid.ofRows
theorem box19941_30_gram308_right_eq : splitChild? row19941Orientation.signs box19941_30_gram307_left 0 0 4 11 (52331092921398) true = box19941_30_gram308_right := by decide +kernel

theorem box19941_30_gram320_run : box19941_30_gram308_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram308_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram308_right

def box19941_30_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram308_right 0 0 1 11 (86013174373092) false).map Grid.toRows)
def box19941_30_gram320_left : Option (Grid 12) := box19941_30_gram320_leftRows.map Grid.ofRows
theorem box19941_30_gram320_left_eq : splitChild? row19941Orientation.signs box19941_30_gram308_right 0 0 1 11 (86013174373092) false = box19941_30_gram320_left := by decide +kernel

def box19941_30_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram308_right 0 0 1 11 (86013174373092) true).map Grid.toRows)
def box19941_30_gram320_right : Option (Grid 12) := box19941_30_gram320_rightRows.map Grid.ofRows
theorem box19941_30_gram320_right_eq : splitChild? row19941Orientation.signs box19941_30_gram308_right 0 0 1 11 (86013174373092) true = box19941_30_gram320_right := by decide +kernel

theorem box19941_30_gram321_run : box19941_30_gram320_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram320_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram320_left

def box19941_30_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram320_left 0 0 3 11 (-108467895340889) false).map Grid.toRows)
def box19941_30_gram321_left : Option (Grid 12) := box19941_30_gram321_leftRows.map Grid.ofRows
theorem box19941_30_gram321_left_eq : splitChild? row19941Orientation.signs box19941_30_gram320_left 0 0 3 11 (-108467895340889) false = box19941_30_gram321_left := by decide +kernel

def box19941_30_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram320_left 0 0 3 11 (-108467895340889) true).map Grid.toRows)
def box19941_30_gram321_right : Option (Grid 12) := box19941_30_gram321_rightRows.map Grid.ofRows
theorem box19941_30_gram321_right_eq : splitChild? row19941Orientation.signs box19941_30_gram320_left 0 0 3 11 (-108467895340889) true = box19941_30_gram321_right := by decide +kernel

def box19941_30_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram321_left.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708187b381b3b731))).map Grid.toRows)
def box19941_30_gram322_run0 : Option (Grid 12) := box19941_30_gram322_run0Rows.map Grid.ofRows
theorem box19941_30_gram322_run0_eq : (box19941_30_gram321_left.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708187b381b3b731)) = box19941_30_gram322_run0 := by decide +kernel

theorem box19941_30_gram322_run : box19941_30_gram321_left.bind (run row19941Orientation.signs 11 0x65716120605250b16571b0736153708187b381b3b731) = box19941_30_gram322_run0 :=
  box19941_30_gram322_run0_eq

def box19941_30_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram322_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
def box19941_30_gram322_left : Option (Grid 12) := box19941_30_gram322_leftRows.map Grid.ofRows
theorem box19941_30_gram322_left_eq : splitChild? row19941Orientation.signs box19941_30_gram322_run0 0 0 4 11 (63558453405296) false = box19941_30_gram322_left := by decide +kernel

def box19941_30_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram322_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
def box19941_30_gram322_right : Option (Grid 12) := box19941_30_gram322_rightRows.map Grid.ofRows
theorem box19941_30_gram322_right_eq : splitChild? row19941Orientation.signs box19941_30_gram322_run0 0 0 4 11 (63558453405296) true = box19941_30_gram322_right := by decide +kernel

def box19941_30_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram320_right.bind (run row19941Orientation.signs 3 0xa2b5b251b731))).map Grid.toRows)
def box19941_30_gram354_run0 : Option (Grid 12) := box19941_30_gram354_run0Rows.map Grid.ofRows
theorem box19941_30_gram354_run0_eq : (box19941_30_gram320_right.bind (run row19941Orientation.signs 3 0xa2b5b251b731)) = box19941_30_gram354_run0 := by decide +kernel

theorem box19941_30_gram354_run : box19941_30_gram320_right.bind (run row19941Orientation.signs 3 0xa2b5b251b731) = box19941_30_gram354_run0 :=
  box19941_30_gram354_run0_eq

def box19941_30_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram354_run0 0 0 3 11 (-108467895340889) false).map Grid.toRows)
def box19941_30_gram354_left : Option (Grid 12) := box19941_30_gram354_leftRows.map Grid.ofRows
theorem box19941_30_gram354_left_eq : splitChild? row19941Orientation.signs box19941_30_gram354_run0 0 0 3 11 (-108467895340889) false = box19941_30_gram354_left := by decide +kernel

def box19941_30_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram354_run0 0 0 3 11 (-108467895340889) true).map Grid.toRows)
def box19941_30_gram354_right : Option (Grid 12) := box19941_30_gram354_rightRows.map Grid.ofRows
theorem box19941_30_gram354_right_eq : splitChild? row19941Orientation.signs box19941_30_gram354_run0 0 0 3 11 (-108467895340889) true = box19941_30_gram354_right := by decide +kernel

theorem box19941_30_gram397_run : box19941_30_gram305_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram305_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram305_right

def box19941_30_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram305_right 0 0 1 11 (97240534856990) false).map Grid.toRows)
def box19941_30_gram397_left : Option (Grid 12) := box19941_30_gram397_leftRows.map Grid.ofRows
theorem box19941_30_gram397_left_eq : splitChild? row19941Orientation.signs box19941_30_gram305_right 0 0 1 11 (97240534856990) false = box19941_30_gram397_left := by decide +kernel

def box19941_30_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram305_right 0 0 1 11 (97240534856990) true).map Grid.toRows)
def box19941_30_gram397_right : Option (Grid 12) := box19941_30_gram397_rightRows.map Grid.ofRows
theorem box19941_30_gram397_right_eq : splitChild? row19941Orientation.signs box19941_30_gram305_right 0 0 1 11 (97240534856990) true = box19941_30_gram397_right := by decide +kernel

def box19941_30_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram397_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_30_gram398_run0 : Option (Grid 12) := box19941_30_gram398_run0Rows.map Grid.ofRows
theorem box19941_30_gram398_run0_eq : (box19941_30_gram397_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram398_run0 := by decide +kernel

theorem box19941_30_gram398_run : box19941_30_gram397_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram398_run0 :=
  box19941_30_gram398_run0_eq

def box19941_30_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram398_run0 0 0 4 11 (97240534856990) false).map Grid.toRows)
def box19941_30_gram398_left : Option (Grid 12) := box19941_30_gram398_leftRows.map Grid.ofRows
theorem box19941_30_gram398_left_eq : splitChild? row19941Orientation.signs box19941_30_gram398_run0 0 0 4 11 (97240534856990) false = box19941_30_gram398_left := by decide +kernel

def box19941_30_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram398_run0 0 0 4 11 (97240534856990) true).map Grid.toRows)
def box19941_30_gram398_right : Option (Grid 12) := box19941_30_gram398_rightRows.map Grid.ofRows
theorem box19941_30_gram398_right_eq : splitChild? row19941Orientation.signs box19941_30_gram398_run0 0 0 4 11 (97240534856990) true = box19941_30_gram398_right := by decide +kernel

def box19941_30_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram397_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_30_gram437_run0 : Option (Grid 12) := box19941_30_gram437_run0Rows.map Grid.ofRows
theorem box19941_30_gram437_run0_eq : (box19941_30_gram397_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_30_gram437_run0 := by decide +kernel

theorem box19941_30_gram437_run : box19941_30_gram397_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_30_gram437_run0 :=
  box19941_30_gram437_run0_eq

def box19941_30_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram437_run0 0 0 4 11 (97240534856990) false).map Grid.toRows)
def box19941_30_gram437_left : Option (Grid 12) := box19941_30_gram437_leftRows.map Grid.ofRows
theorem box19941_30_gram437_left_eq : splitChild? row19941Orientation.signs box19941_30_gram437_run0 0 0 4 11 (97240534856990) false = box19941_30_gram437_left := by decide +kernel

def box19941_30_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram437_run0 0 0 4 11 (97240534856990) true).map Grid.toRows)
def box19941_30_gram437_right : Option (Grid 12) := box19941_30_gram437_rightRows.map Grid.ofRows
theorem box19941_30_gram437_right_eq : splitChild? row19941Orientation.signs box19941_30_gram437_run0 0 0 4 11 (97240534856990) true = box19941_30_gram437_right := by decide +kernel

def box19941_30_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram0_right.bind (run row19941Orientation.signs 24 0x61204210605260325021213032102153213032102153213032102153213032102153213032102153b351b25121303210))).map Grid.toRows)
def box19941_30_gram506_run0 : Option (Grid 12) := box19941_30_gram506_run0Rows.map Grid.ofRows
theorem box19941_30_gram506_run0_eq : (box19941_30_gram0_right.bind (run row19941Orientation.signs 24 0x61204210605260325021213032102153213032102153213032102153213032102153213032102153b351b25121303210)) = box19941_30_gram506_run0 := by decide +kernel

theorem box19941_30_gram506_run : box19941_30_gram0_right.bind (run row19941Orientation.signs 24 0x61204210605260325021213032102153213032102153213032102153213032102153213032102153b351b25121303210) = box19941_30_gram506_run0 :=
  box19941_30_gram506_run0_eq

def box19941_30_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_run0 0 0 4 11 (119695255824787) false).map Grid.toRows)
def box19941_30_gram506_left : Option (Grid 12) := box19941_30_gram506_leftRows.map Grid.ofRows
theorem box19941_30_gram506_left_eq : splitChild? row19941Orientation.signs box19941_30_gram506_run0 0 0 4 11 (119695255824787) false = box19941_30_gram506_left := by decide +kernel

def box19941_30_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_run0 0 0 4 11 (119695255824787) true).map Grid.toRows)
def box19941_30_gram506_right : Option (Grid 12) := box19941_30_gram506_rightRows.map Grid.ofRows
theorem box19941_30_gram506_right_eq : splitChild? row19941Orientation.signs box19941_30_gram506_run0 0 0 4 11 (119695255824787) true = box19941_30_gram506_right := by decide +kernel

theorem box19941_30_gram507_run : box19941_30_gram506_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram506_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram506_left

def box19941_30_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_left 0 0 3 11 (-78032444626413) false).map Grid.toRows)
def box19941_30_gram507_left : Option (Grid 12) := box19941_30_gram507_leftRows.map Grid.ofRows
theorem box19941_30_gram507_left_eq : splitChild? row19941Orientation.signs box19941_30_gram506_left 0 0 3 11 (-78032444626413) false = box19941_30_gram507_left := by decide +kernel

def box19941_30_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram506_left 0 0 3 11 (-78032444626413) true).map Grid.toRows)
def box19941_30_gram507_right : Option (Grid 12) := box19941_30_gram507_rightRows.map Grid.ofRows
theorem box19941_30_gram507_right_eq : splitChild? row19941Orientation.signs box19941_30_gram506_left 0 0 3 11 (-78032444626413) true = box19941_30_gram507_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
