module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box22706_10_start : Option (Grid 12) := box22706_10_startRows.map Grid.ofRows
theorem box22706_10_start_eq : (some (angleStart row22706Pattern row22706Cuts (207482242207841, 207851678114774))) = box22706_10_start := by decide +kernel

def box22706_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351853121303210))).map Grid.toRows)
def box22706_10_gram0_run0 : Option (Grid 12) := box22706_10_gram0_run0Rows.map Grid.ofRows
theorem box22706_10_gram0_run0_eq : (box22706_10_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351853121303210)) = box22706_10_gram0_run0 := by decide +kernel

theorem box22706_10_gram0_run : box22706_10_start.bind (run row22706Orientation.signs 11 0x50315021213032102153857153717351853121303210) = box22706_10_gram0_run0 :=
  box22706_10_gram0_run0_eq

def box22706_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram0_run0 0 0 4 5 (117061413710058) false).map Grid.toRows)
def box22706_10_gram0_left : Option (Grid 12) := box22706_10_gram0_leftRows.map Grid.ofRows
theorem box22706_10_gram0_left_eq : splitChild? row22706Orientation.signs box22706_10_gram0_run0 0 0 4 5 (117061413710058) false = box22706_10_gram0_left := by decide +kernel

def box22706_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram0_run0 0 0 4 5 (117061413710058) true).map Grid.toRows)
def box22706_10_gram0_right : Option (Grid 12) := box22706_10_gram0_rightRows.map Grid.ofRows
theorem box22706_10_gram0_right_eq : splitChild? row22706Orientation.signs box22706_10_gram0_run0 0 0 4 5 (117061413710058) true = box22706_10_gram0_right := by decide +kernel

def box22706_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram0_left.bind (run row22706Orientation.signs 9 0x321021537532213032102153213032102153))).map Grid.toRows)
def box22706_10_gram1_run0 : Option (Grid 12) := box22706_10_gram1_run0Rows.map Grid.ofRows
theorem box22706_10_gram1_run0_eq : (box22706_10_gram0_left.bind (run row22706Orientation.signs 9 0x321021537532213032102153213032102153)) = box22706_10_gram1_run0 := by decide +kernel

theorem box22706_10_gram1_run : box22706_10_gram0_left.bind (run row22706Orientation.signs 9 0x321021537532213032102153213032102153) = box22706_10_gram1_run0 :=
  box22706_10_gram1_run0_eq

def box22706_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram1_run0 0 0 4 5 (72829797055200) false).map Grid.toRows)
def box22706_10_gram1_left : Option (Grid 12) := box22706_10_gram1_leftRows.map Grid.ofRows
theorem box22706_10_gram1_left_eq : splitChild? row22706Orientation.signs box22706_10_gram1_run0 0 0 4 5 (72829797055200) false = box22706_10_gram1_left := by decide +kernel

def box22706_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram1_run0 0 0 4 5 (72829797055200) true).map Grid.toRows)
def box22706_10_gram1_right : Option (Grid 12) := box22706_10_gram1_rightRows.map Grid.ofRows
theorem box22706_10_gram1_right_eq : splitChild? row22706Orientation.signs box22706_10_gram1_run0 0 0 4 5 (72829797055200) true = box22706_10_gram1_right := by decide +kernel

def box22706_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154))).map Grid.toRows)
def box22706_10_gram3_run0 : Option (Grid 12) := box22706_10_gram3_run0Rows.map Grid.ofRows
theorem box22706_10_gram3_run0_eq : (box22706_10_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154)) = box22706_10_gram3_run0 := by decide +kernel

theorem box22706_10_gram3_run : box22706_10_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154) = box22706_10_gram3_run0 :=
  box22706_10_gram3_run0_eq

def box22706_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram3_run0 0 0 0 5 (169443780206877) false).map Grid.toRows)
def box22706_10_gram3_left : Option (Grid 12) := box22706_10_gram3_leftRows.map Grid.ofRows
theorem box22706_10_gram3_left_eq : splitChild? row22706Orientation.signs box22706_10_gram3_run0 0 0 0 5 (169443780206877) false = box22706_10_gram3_left := by decide +kernel

def box22706_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram3_run0 0 0 0 5 (169443780206877) true).map Grid.toRows)
def box22706_10_gram3_right : Option (Grid 12) := box22706_10_gram3_rightRows.map Grid.ofRows
theorem box22706_10_gram3_right_eq : splitChild? row22706Orientation.signs box22706_10_gram3_run0 0 0 0 5 (169443780206877) true = box22706_10_gram3_right := by decide +kernel

theorem box22706_10_gram5_run : box22706_10_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_10_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_10_gram3_right

def box22706_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram3_right 0 0 4 5 (94945605382629) false).map Grid.toRows)
def box22706_10_gram5_left : Option (Grid 12) := box22706_10_gram5_leftRows.map Grid.ofRows
theorem box22706_10_gram5_left_eq : splitChild? row22706Orientation.signs box22706_10_gram3_right 0 0 4 5 (94945605382629) false = box22706_10_gram5_left := by decide +kernel

def box22706_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram3_right 0 0 4 5 (94945605382629) true).map Grid.toRows)
def box22706_10_gram5_right : Option (Grid 12) := box22706_10_gram5_rightRows.map Grid.ofRows
theorem box22706_10_gram5_right_eq : splitChild? row22706Orientation.signs box22706_10_gram3_right 0 0 4 5 (94945605382629) true = box22706_10_gram5_right := by decide +kernel

def box22706_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154))).map Grid.toRows)
def box22706_10_gram6_run0 : Option (Grid 12) := box22706_10_gram6_run0Rows.map Grid.ofRows
theorem box22706_10_gram6_run0_eq : (box22706_10_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154)) = box22706_10_gram6_run0 := by decide +kernel

theorem box22706_10_gram6_run : box22706_10_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154) = box22706_10_gram6_run0 :=
  box22706_10_gram6_run0_eq

def box22706_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram6_run0 0 0 0 5 (188647729160825) false).map Grid.toRows)
def box22706_10_gram6_left : Option (Grid 12) := box22706_10_gram6_leftRows.map Grid.ofRows
theorem box22706_10_gram6_left_eq : splitChild? row22706Orientation.signs box22706_10_gram6_run0 0 0 0 5 (188647729160825) false = box22706_10_gram6_left := by decide +kernel

def box22706_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram6_run0 0 0 0 5 (188647729160825) true).map Grid.toRows)
def box22706_10_gram6_right : Option (Grid 12) := box22706_10_gram6_rightRows.map Grid.ofRows
theorem box22706_10_gram6_right_eq : splitChild? row22706Orientation.signs box22706_10_gram6_run0 0 0 0 5 (188647729160825) true = box22706_10_gram6_right := by decide +kernel

def box22706_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram0_right.bind (run row22706Orientation.signs 5 0x21303210215332102153))).map Grid.toRows)
def box22706_10_gram36_run0 : Option (Grid 12) := box22706_10_gram36_run0Rows.map Grid.ofRows
theorem box22706_10_gram36_run0_eq : (box22706_10_gram0_right.bind (run row22706Orientation.signs 5 0x21303210215332102153)) = box22706_10_gram36_run0 := by decide +kernel

theorem box22706_10_gram36_run : box22706_10_gram0_right.bind (run row22706Orientation.signs 5 0x21303210215332102153) = box22706_10_gram36_run0 :=
  box22706_10_gram36_run0_eq

def box22706_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram36_run0 0 0 4 5 (160520629495033) false).map Grid.toRows)
def box22706_10_gram36_left : Option (Grid 12) := box22706_10_gram36_leftRows.map Grid.ofRows
theorem box22706_10_gram36_left_eq : splitChild? row22706Orientation.signs box22706_10_gram36_run0 0 0 4 5 (160520629495033) false = box22706_10_gram36_left := by decide +kernel

def box22706_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram36_run0 0 0 4 5 (160520629495033) true).map Grid.toRows)
def box22706_10_gram36_right : Option (Grid 12) := box22706_10_gram36_rightRows.map Grid.ofRows
theorem box22706_10_gram36_right_eq : splitChild? row22706Orientation.signs box22706_10_gram36_run0 0 0 4 5 (160520629495033) true = box22706_10_gram36_right := by decide +kernel

def box22706_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram36_left.bind (run row22706Orientation.signs 5 0x9541a34164904375a154))).map Grid.toRows)
def box22706_10_gram37_run0 : Option (Grid 12) := box22706_10_gram37_run0Rows.map Grid.ofRows
theorem box22706_10_gram37_run0_eq : (box22706_10_gram36_left.bind (run row22706Orientation.signs 5 0x9541a34164904375a154)) = box22706_10_gram37_run0 := by decide +kernel

theorem box22706_10_gram37_run : box22706_10_gram36_left.bind (run row22706Orientation.signs 5 0x9541a34164904375a154) = box22706_10_gram37_run0 :=
  box22706_10_gram37_run0_eq

def box22706_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram37_run0 0 0 0 5 (169443780206877) false).map Grid.toRows)
def box22706_10_gram37_left : Option (Grid 12) := box22706_10_gram37_leftRows.map Grid.ofRows
theorem box22706_10_gram37_left_eq : splitChild? row22706Orientation.signs box22706_10_gram37_run0 0 0 0 5 (169443780206877) false = box22706_10_gram37_left := by decide +kernel

def box22706_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram37_run0 0 0 0 5 (169443780206877) true).map Grid.toRows)
def box22706_10_gram37_right : Option (Grid 12) := box22706_10_gram37_rightRows.map Grid.ofRows
theorem box22706_10_gram37_right_eq : splitChild? row22706Orientation.signs box22706_10_gram37_run0 0 0 0 5 (169443780206877) true = box22706_10_gram37_right := by decide +kernel

def box22706_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_10_gram37_right.bind (run row22706Orientation.signs 3 0x6490a0514051))).map Grid.toRows)
def box22706_10_gram39_run0 : Option (Grid 12) := box22706_10_gram39_run0Rows.map Grid.ofRows
theorem box22706_10_gram39_run0_eq : (box22706_10_gram37_right.bind (run row22706Orientation.signs 3 0x6490a0514051)) = box22706_10_gram39_run0 := by decide +kernel

theorem box22706_10_gram39_run : box22706_10_gram37_right.bind (run row22706Orientation.signs 3 0x6490a0514051) = box22706_10_gram39_run0 :=
  box22706_10_gram39_run0_eq

def box22706_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram39_run0 0 0 4 5 (138791021602545) false).map Grid.toRows)
def box22706_10_gram39_left : Option (Grid 12) := box22706_10_gram39_leftRows.map Grid.ofRows
theorem box22706_10_gram39_left_eq : splitChild? row22706Orientation.signs box22706_10_gram39_run0 0 0 4 5 (138791021602545) false = box22706_10_gram39_left := by decide +kernel

def box22706_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_10_gram39_run0 0 0 4 5 (138791021602545) true).map Grid.toRows)
def box22706_10_gram39_right : Option (Grid 12) := box22706_10_gram39_rightRows.map Grid.ofRows
theorem box22706_10_gram39_right_eq : splitChild? row22706Orientation.signs box22706_10_gram39_run0 0 0 4 5 (138791021602545) true = box22706_10_gram39_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
