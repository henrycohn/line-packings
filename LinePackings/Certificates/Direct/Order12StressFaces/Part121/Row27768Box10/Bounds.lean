module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27768_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27768Pattern row27768Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27768_10_start : Option (Grid 12) := box27768_10_startRows.map Grid.ofRows
theorem box27768_10_start_eq : (some (angleStart row27768Pattern row27768Cuts (207482242207841, 207851678114774))) = box27768_10_start := by decide +kernel

def box27768_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210))).map Grid.toRows)
def box27768_10_gram0_run0 : Option (Grid 12) := box27768_10_gram0_run0Rows.map Grid.ofRows
theorem box27768_10_gram0_run0_eq : (box27768_10_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210)) = box27768_10_gram0_run0 := by decide +kernel

theorem box27768_10_gram0_run : box27768_10_start.bind (run row27768Orientation.signs 7 0x2130321087a175a1924021303210) = box27768_10_gram0_run0 :=
  box27768_10_gram0_run0_eq

def box27768_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_run0 0 0 0 5 (118224929257558) false).map Grid.toRows)
def box27768_10_gram0_left : Option (Grid 12) := box27768_10_gram0_leftRows.map Grid.ofRows
theorem box27768_10_gram0_left_eq : splitChild? row27768Orientation.signs box27768_10_gram0_run0 0 0 0 5 (118224929257558) false = box27768_10_gram0_left := by decide +kernel

def box27768_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_run0 0 0 0 5 (118224929257558) true).map Grid.toRows)
def box27768_10_gram0_right : Option (Grid 12) := box27768_10_gram0_rightRows.map Grid.ofRows
theorem box27768_10_gram0_right_eq : splitChild? row27768Orientation.signs box27768_10_gram0_run0 0 0 0 5 (118224929257558) true = box27768_10_gram0_right := by decide +kernel

theorem box27768_10_gram1_run : box27768_10_gram0_left.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram0_left :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram0_left

def box27768_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_left 0 0 1 2 (89150402626726) false).map Grid.toRows)
def box27768_10_gram1_left : Option (Grid 12) := box27768_10_gram1_leftRows.map Grid.ofRows
theorem box27768_10_gram1_left_eq : splitChild? row27768Orientation.signs box27768_10_gram0_left 0 0 1 2 (89150402626726) false = box27768_10_gram1_left := by decide +kernel

def box27768_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_left 0 0 1 2 (89150402626726) true).map Grid.toRows)
def box27768_10_gram1_right : Option (Grid 12) := box27768_10_gram1_rightRows.map Grid.ofRows
theorem box27768_10_gram1_right_eq : splitChild? row27768Orientation.signs box27768_10_gram0_left 0 0 1 2 (89150402626726) true = box27768_10_gram1_right := by decide +kernel

theorem box27768_10_gram2_run : box27768_10_gram1_left.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram1_left :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram1_left

def box27768_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram1_left 0 0 0 5 (73411554828950) false).map Grid.toRows)
def box27768_10_gram2_left : Option (Grid 12) := box27768_10_gram2_leftRows.map Grid.ofRows
theorem box27768_10_gram2_left_eq : splitChild? row27768Orientation.signs box27768_10_gram1_left 0 0 0 5 (73411554828950) false = box27768_10_gram2_left := by decide +kernel

def box27768_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram1_left 0 0 0 5 (73411554828950) true).map Grid.toRows)
def box27768_10_gram2_right : Option (Grid 12) := box27768_10_gram2_rightRows.map Grid.ofRows
theorem box27768_10_gram2_right_eq : splitChild? row27768Orientation.signs box27768_10_gram1_left 0 0 0 5 (73411554828950) true = box27768_10_gram2_right := by decide +kernel

theorem box27768_10_gram8_run : box27768_10_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram2_right

def box27768_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram2_right 0 0 1 2 (56778060745488) false).map Grid.toRows)
def box27768_10_gram8_left : Option (Grid 12) := box27768_10_gram8_leftRows.map Grid.ofRows
theorem box27768_10_gram8_left_eq : splitChild? row27768Orientation.signs box27768_10_gram2_right 0 0 1 2 (56778060745488) false = box27768_10_gram8_left := by decide +kernel

def box27768_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram2_right 0 0 1 2 (56778060745488) true).map Grid.toRows)
def box27768_10_gram8_right : Option (Grid 12) := box27768_10_gram8_rightRows.map Grid.ofRows
theorem box27768_10_gram8_right_eq : splitChild? row27768Orientation.signs box27768_10_gram2_right 0 0 1 2 (56778060745488) true = box27768_10_gram8_right := by decide +kernel

theorem box27768_10_gram52_run : box27768_10_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram0_right

def box27768_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_right 0 0 1 2 (89150402626726) false).map Grid.toRows)
def box27768_10_gram52_left : Option (Grid 12) := box27768_10_gram52_leftRows.map Grid.ofRows
theorem box27768_10_gram52_left_eq : splitChild? row27768Orientation.signs box27768_10_gram0_right 0 0 1 2 (89150402626726) false = box27768_10_gram52_left := by decide +kernel

def box27768_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram0_right 0 0 1 2 (89150402626726) true).map Grid.toRows)
def box27768_10_gram52_right : Option (Grid 12) := box27768_10_gram52_rightRows.map Grid.ofRows
theorem box27768_10_gram52_right_eq : splitChild? row27768Orientation.signs box27768_10_gram0_right 0 0 1 2 (89150402626726) true = box27768_10_gram52_right := by decide +kernel

theorem box27768_10_gram53_run : box27768_10_gram52_left.bind (run row27768Orientation.signs 0 0x0) = box27768_10_gram52_left :=
  run_from_zero row27768Orientation.signs 0 box27768_10_gram52_left

def box27768_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram52_left 0 0 0 5 (163038303686166) false).map Grid.toRows)
def box27768_10_gram53_left : Option (Grid 12) := box27768_10_gram53_leftRows.map Grid.ofRows
theorem box27768_10_gram53_left_eq : splitChild? row27768Orientation.signs box27768_10_gram52_left 0 0 0 5 (163038303686166) false = box27768_10_gram53_left := by decide +kernel

def box27768_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram52_left 0 0 0 5 (163038303686166) true).map Grid.toRows)
def box27768_10_gram53_right : Option (Grid 12) := box27768_10_gram53_rightRows.map Grid.ofRows
theorem box27768_10_gram53_right_eq : splitChild? row27768Orientation.signs box27768_10_gram52_left 0 0 0 5 (163038303686166) true = box27768_10_gram53_right := by decide +kernel

def box27768_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram53_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
def box27768_10_gram54_run0 : Option (Grid 12) := box27768_10_gram54_run0Rows.map Grid.ofRows
theorem box27768_10_gram54_run0_eq : (box27768_10_gram53_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_10_gram54_run0 := by decide +kernel

theorem box27768_10_gram54_run : box27768_10_gram53_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_10_gram54_run0 :=
  box27768_10_gram54_run0_eq

def box27768_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram54_run0 0 0 1 2 (56778060745488) false).map Grid.toRows)
def box27768_10_gram54_left : Option (Grid 12) := box27768_10_gram54_leftRows.map Grid.ofRows
theorem box27768_10_gram54_left_eq : splitChild? row27768Orientation.signs box27768_10_gram54_run0 0 0 1 2 (56778060745488) false = box27768_10_gram54_left := by decide +kernel

def box27768_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram54_run0 0 0 1 2 (56778060745488) true).map Grid.toRows)
def box27768_10_gram54_right : Option (Grid 12) := box27768_10_gram54_rightRows.map Grid.ofRows
theorem box27768_10_gram54_right_eq : splitChild? row27768Orientation.signs box27768_10_gram54_run0 0 0 1 2 (56778060745488) true = box27768_10_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
