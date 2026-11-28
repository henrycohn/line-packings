module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27773_10_start : Option (Grid 12) := box27773_10_startRows.map Grid.ofRows
theorem box27773_10_start_eq : (some (angleStart row27773Pattern row27773Cuts (207482242207841, 207851678114774))) = box27773_10_start := by decide +kernel

def box27773_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649254a781))).map Grid.toRows)
def box27773_10_gram0_run0 : Option (Grid 12) := box27773_10_gram0_run0Rows.map Grid.ofRows
theorem box27773_10_gram0_run0_eq : (box27773_10_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649254a781)) = box27773_10_gram0_run0 := by decide +kernel

theorem box27773_10_gram0_run : box27773_10_start.bind (run row27773Orientation.signs 7 0x21303210a6b4b764b2649254a781) = box27773_10_gram0_run0 :=
  box27773_10_gram0_run0_eq

def box27773_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_run0 0 0 0 5 (118224929257558) false).map Grid.toRows)
def box27773_10_gram0_left : Option (Grid 12) := box27773_10_gram0_leftRows.map Grid.ofRows
theorem box27773_10_gram0_left_eq : splitChild? row27773Orientation.signs box27773_10_gram0_run0 0 0 0 5 (118224929257558) false = box27773_10_gram0_left := by decide +kernel

def box27773_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_run0 0 0 0 5 (118224929257558) true).map Grid.toRows)
def box27773_10_gram0_right : Option (Grid 12) := box27773_10_gram0_rightRows.map Grid.ofRows
theorem box27773_10_gram0_right_eq : splitChild? row27773Orientation.signs box27773_10_gram0_run0 0 0 0 5 (118224929257558) true = box27773_10_gram0_right := by decide +kernel

theorem box27773_10_gram1_run : box27773_10_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram0_left

def box27773_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_left 0 0 1 2 (89150402626726) false).map Grid.toRows)
def box27773_10_gram1_left : Option (Grid 12) := box27773_10_gram1_leftRows.map Grid.ofRows
theorem box27773_10_gram1_left_eq : splitChild? row27773Orientation.signs box27773_10_gram0_left 0 0 1 2 (89150402626726) false = box27773_10_gram1_left := by decide +kernel

def box27773_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_left 0 0 1 2 (89150402626726) true).map Grid.toRows)
def box27773_10_gram1_right : Option (Grid 12) := box27773_10_gram1_rightRows.map Grid.ofRows
theorem box27773_10_gram1_right_eq : splitChild? row27773Orientation.signs box27773_10_gram0_left 0 0 1 2 (89150402626726) true = box27773_10_gram1_right := by decide +kernel

def box27773_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_10_gram2_run0 : Option (Grid 12) := box27773_10_gram2_run0Rows.map Grid.ofRows
theorem box27773_10_gram2_run0_eq : (box27773_10_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_10_gram2_run0 := by decide +kernel

theorem box27773_10_gram2_run : box27773_10_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_10_gram2_run0 :=
  box27773_10_gram2_run0_eq

def box27773_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram2_run0 0 0 0 5 (73411554828950) false).map Grid.toRows)
def box27773_10_gram2_left : Option (Grid 12) := box27773_10_gram2_leftRows.map Grid.ofRows
theorem box27773_10_gram2_left_eq : splitChild? row27773Orientation.signs box27773_10_gram2_run0 0 0 0 5 (73411554828950) false = box27773_10_gram2_left := by decide +kernel

def box27773_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram2_run0 0 0 0 5 (73411554828950) true).map Grid.toRows)
def box27773_10_gram2_right : Option (Grid 12) := box27773_10_gram2_rightRows.map Grid.ofRows
theorem box27773_10_gram2_right_eq : splitChild? row27773Orientation.signs box27773_10_gram2_run0 0 0 0 5 (73411554828950) true = box27773_10_gram2_right := by decide +kernel

theorem box27773_10_gram6_run : box27773_10_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram2_right

def box27773_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram2_right 0 0 1 2 (56778060745488) false).map Grid.toRows)
def box27773_10_gram6_left : Option (Grid 12) := box27773_10_gram6_leftRows.map Grid.ofRows
theorem box27773_10_gram6_left_eq : splitChild? row27773Orientation.signs box27773_10_gram2_right 0 0 1 2 (56778060745488) false = box27773_10_gram6_left := by decide +kernel

def box27773_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram2_right 0 0 1 2 (56778060745488) true).map Grid.toRows)
def box27773_10_gram6_right : Option (Grid 12) := box27773_10_gram6_rightRows.map Grid.ofRows
theorem box27773_10_gram6_right_eq : splitChild? row27773Orientation.signs box27773_10_gram2_right 0 0 1 2 (56778060745488) true = box27773_10_gram6_right := by decide +kernel

theorem box27773_10_gram48_run : box27773_10_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram0_right

def box27773_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_right 0 0 1 2 (89150402626726) false).map Grid.toRows)
def box27773_10_gram48_left : Option (Grid 12) := box27773_10_gram48_leftRows.map Grid.ofRows
theorem box27773_10_gram48_left_eq : splitChild? row27773Orientation.signs box27773_10_gram0_right 0 0 1 2 (89150402626726) false = box27773_10_gram48_left := by decide +kernel

def box27773_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram0_right 0 0 1 2 (89150402626726) true).map Grid.toRows)
def box27773_10_gram48_right : Option (Grid 12) := box27773_10_gram48_rightRows.map Grid.ofRows
theorem box27773_10_gram48_right_eq : splitChild? row27773Orientation.signs box27773_10_gram0_right 0 0 1 2 (89150402626726) true = box27773_10_gram48_right := by decide +kernel

def box27773_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram48_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_10_gram49_run0 : Option (Grid 12) := box27773_10_gram49_run0Rows.map Grid.ofRows
theorem box27773_10_gram49_run0_eq : (box27773_10_gram48_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_10_gram49_run0 := by decide +kernel

theorem box27773_10_gram49_run : box27773_10_gram48_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_10_gram49_run0 :=
  box27773_10_gram49_run0_eq

def box27773_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram49_run0 0 0 0 5 (163038303686166) false).map Grid.toRows)
def box27773_10_gram49_left : Option (Grid 12) := box27773_10_gram49_leftRows.map Grid.ofRows
theorem box27773_10_gram49_left_eq : splitChild? row27773Orientation.signs box27773_10_gram49_run0 0 0 0 5 (163038303686166) false = box27773_10_gram49_left := by decide +kernel

def box27773_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram49_run0 0 0 0 5 (163038303686166) true).map Grid.toRows)
def box27773_10_gram49_right : Option (Grid 12) := box27773_10_gram49_rightRows.map Grid.ofRows
theorem box27773_10_gram49_right_eq : splitChild? row27773Orientation.signs box27773_10_gram49_run0 0 0 0 5 (163038303686166) true = box27773_10_gram49_right := by decide +kernel

def box27773_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram49_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_10_gram50_run0 : Option (Grid 12) := box27773_10_gram50_run0Rows.map Grid.ofRows
theorem box27773_10_gram50_run0_eq : (box27773_10_gram49_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_10_gram50_run0 := by decide +kernel

theorem box27773_10_gram50_run : box27773_10_gram49_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_10_gram50_run0 :=
  box27773_10_gram50_run0_eq

def box27773_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram50_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
def box27773_10_gram50_left : Option (Grid 12) := box27773_10_gram50_leftRows.map Grid.ofRows
theorem box27773_10_gram50_left_eq : splitChild? row27773Orientation.signs box27773_10_gram50_run0 0 0 1 2 (56778060745488) false = box27773_10_gram50_left := by decide +kernel

def box27773_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram50_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
def box27773_10_gram50_right : Option (Grid 12) := box27773_10_gram50_rightRows.map Grid.ofRows
theorem box27773_10_gram50_right_eq : splitChild? row27773Orientation.signs box27773_10_gram50_run0 0 0 1 2 (56778060745488) true = box27773_10_gram50_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
