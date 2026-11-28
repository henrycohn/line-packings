module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box21110_11_start : Option (Grid 12) := box21110_11_startRows.map Grid.ofRows
theorem box21110_11_start_eq : (some (angleStart row21110Pattern row21110Cuts (207851678114774, 208221114021707))) = box21110_11_start := by decide +kernel

def box21110_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_start.bind (run row21110Orientation.signs 5 0x90438531614054206310))).map Grid.toRows)
def box21110_11_gram0_run0 : Option (Grid 12) := box21110_11_gram0_run0Rows.map Grid.ofRows
theorem box21110_11_gram0_run0_eq : (box21110_11_start.bind (run row21110Orientation.signs 5 0x90438531614054206310)) = box21110_11_gram0_run0 := by decide +kernel

theorem box21110_11_gram0_run : box21110_11_start.bind (run row21110Orientation.signs 5 0x90438531614054206310) = box21110_11_gram0_run0 :=
  box21110_11_gram0_run0_eq

def box21110_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram0_run0 0 0 0 7 (128612809268465) false).map Grid.toRows)
def box21110_11_gram0_left : Option (Grid 12) := box21110_11_gram0_leftRows.map Grid.ofRows
theorem box21110_11_gram0_left_eq : splitChild? row21110Orientation.signs box21110_11_gram0_run0 0 0 0 7 (128612809268465) false = box21110_11_gram0_left := by decide +kernel

def box21110_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram0_run0 0 0 0 7 (128612809268465) true).map Grid.toRows)
def box21110_11_gram0_right : Option (Grid 12) := box21110_11_gram0_rightRows.map Grid.ofRows
theorem box21110_11_gram0_right_eq : splitChild? row21110Orientation.signs box21110_11_gram0_run0 0 0 0 7 (128612809268465) true = box21110_11_gram0_right := by decide +kernel

def box21110_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130))).map Grid.toRows)
def box21110_11_gram4_run0 : Option (Grid 12) := box21110_11_gram4_run0Rows.map Grid.ofRows
theorem box21110_11_gram4_run0_eq : (box21110_11_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130)) = box21110_11_gram4_run0 := by decide +kernel

theorem box21110_11_gram4_run : box21110_11_gram0_right.bind (run row21110Orientation.signs 4 0x2130321021532130) = box21110_11_gram4_run0 :=
  box21110_11_gram4_run0_eq

def box21110_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_run0 0 0 0 7 (168416961645086) false).map Grid.toRows)
def box21110_11_gram4_left : Option (Grid 12) := box21110_11_gram4_leftRows.map Grid.ofRows
theorem box21110_11_gram4_left_eq : splitChild? row21110Orientation.signs box21110_11_gram4_run0 0 0 0 7 (168416961645086) false = box21110_11_gram4_left := by decide +kernel

def box21110_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_run0 0 0 0 7 (168416961645086) true).map Grid.toRows)
def box21110_11_gram4_right : Option (Grid 12) := box21110_11_gram4_rightRows.map Grid.ofRows
theorem box21110_11_gram4_right_eq : splitChild? row21110Orientation.signs box21110_11_gram4_run0 0 0 0 7 (168416961645086) true = box21110_11_gram4_right := by decide +kernel

theorem box21110_11_gram5_run : box21110_11_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_11_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_11_gram4_left

def box21110_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_left 0 0 1 2 (85062988361073) false).map Grid.toRows)
def box21110_11_gram5_left : Option (Grid 12) := box21110_11_gram5_leftRows.map Grid.ofRows
theorem box21110_11_gram5_left_eq : splitChild? row21110Orientation.signs box21110_11_gram4_left 0 0 1 2 (85062988361073) false = box21110_11_gram5_left := by decide +kernel

def box21110_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_left 0 0 1 2 (85062988361073) true).map Grid.toRows)
def box21110_11_gram5_right : Option (Grid 12) := box21110_11_gram5_rightRows.map Grid.ofRows
theorem box21110_11_gram5_right_eq : splitChild? row21110Orientation.signs box21110_11_gram4_left 0 0 1 2 (85062988361073) true = box21110_11_gram5_right := by decide +kernel

def box21110_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram5_left.bind (run row21110Orientation.signs 11 0x54103210215353215021321021535321321021533210))).map Grid.toRows)
def box21110_11_gram6_run0 : Option (Grid 12) := box21110_11_gram6_run0Rows.map Grid.ofRows
theorem box21110_11_gram6_run0_eq : (box21110_11_gram5_left.bind (run row21110Orientation.signs 11 0x54103210215353215021321021535321321021533210)) = box21110_11_gram6_run0 := by decide +kernel

theorem box21110_11_gram6_run : box21110_11_gram5_left.bind (run row21110Orientation.signs 11 0x54103210215353215021321021535321321021533210) = box21110_11_gram6_run0 :=
  box21110_11_gram6_run0_eq

def box21110_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram6_run0 0 0 0 7 (148514885456775) false).map Grid.toRows)
def box21110_11_gram6_left : Option (Grid 12) := box21110_11_gram6_leftRows.map Grid.ofRows
theorem box21110_11_gram6_left_eq : splitChild? row21110Orientation.signs box21110_11_gram6_run0 0 0 0 7 (148514885456775) false = box21110_11_gram6_left := by decide +kernel

def box21110_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram6_run0 0 0 0 7 (148514885456775) true).map Grid.toRows)
def box21110_11_gram6_right : Option (Grid 12) := box21110_11_gram6_rightRows.map Grid.ofRows
theorem box21110_11_gram6_right_eq : splitChild? row21110Orientation.signs box21110_11_gram6_run0 0 0 0 7 (148514885456775) true = box21110_11_gram6_right := by decide +kernel

theorem box21110_11_gram28_run : box21110_11_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_11_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_11_gram4_right

def box21110_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_right 0 0 1 2 (85062988361073) false).map Grid.toRows)
def box21110_11_gram28_left : Option (Grid 12) := box21110_11_gram28_leftRows.map Grid.ofRows
theorem box21110_11_gram28_left_eq : splitChild? row21110Orientation.signs box21110_11_gram4_right 0 0 1 2 (85062988361073) false = box21110_11_gram28_left := by decide +kernel

def box21110_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram4_right 0 0 1 2 (85062988361073) true).map Grid.toRows)
def box21110_11_gram28_right : Option (Grid 12) := box21110_11_gram28_rightRows.map Grid.ofRows
theorem box21110_11_gram28_right_eq : splitChild? row21110Orientation.signs box21110_11_gram4_right 0 0 1 2 (85062988361073) true = box21110_11_gram28_right := by decide +kernel

def box21110_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram28_left.bind (run row21110Orientation.signs 3 0x925353213210))).map Grid.toRows)
def box21110_11_gram29_run0 : Option (Grid 12) := box21110_11_gram29_run0Rows.map Grid.ofRows
theorem box21110_11_gram29_run0_eq : (box21110_11_gram28_left.bind (run row21110Orientation.signs 3 0x925353213210)) = box21110_11_gram29_run0 := by decide +kernel

theorem box21110_11_gram29_run : box21110_11_gram28_left.bind (run row21110Orientation.signs 3 0x925353213210) = box21110_11_gram29_run0 :=
  box21110_11_gram29_run0_eq

def box21110_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram29_run0 0 0 0 7 (188319037833396) false).map Grid.toRows)
def box21110_11_gram29_left : Option (Grid 12) := box21110_11_gram29_leftRows.map Grid.ofRows
theorem box21110_11_gram29_left_eq : splitChild? row21110Orientation.signs box21110_11_gram29_run0 0 0 0 7 (188319037833396) false = box21110_11_gram29_left := by decide +kernel

def box21110_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram29_run0 0 0 0 7 (188319037833396) true).map Grid.toRows)
def box21110_11_gram29_right : Option (Grid 12) := box21110_11_gram29_rightRows.map Grid.ofRows
theorem box21110_11_gram29_right_eq : splitChild? row21110Orientation.signs box21110_11_gram29_run0 0 0 0 7 (188319037833396) true = box21110_11_gram29_right := by decide +kernel

theorem box21110_11_gram43_run : box21110_11_gram29_right.bind (run row21110Orientation.signs 0 0x0) = box21110_11_gram29_right :=
  run_from_zero row21110Orientation.signs 0 box21110_11_gram29_right

def box21110_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram29_right 0 0 1 2 (69939485011014) false).map Grid.toRows)
def box21110_11_gram43_left : Option (Grid 12) := box21110_11_gram43_leftRows.map Grid.ofRows
theorem box21110_11_gram43_left_eq : splitChild? row21110Orientation.signs box21110_11_gram29_right 0 0 1 2 (69939485011014) false = box21110_11_gram43_left := by decide +kernel

def box21110_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram29_right 0 0 1 2 (69939485011014) true).map Grid.toRows)
def box21110_11_gram43_right : Option (Grid 12) := box21110_11_gram43_rightRows.map Grid.ofRows
theorem box21110_11_gram43_right_eq : splitChild? row21110Orientation.signs box21110_11_gram29_right 0 0 1 2 (69939485011014) true = box21110_11_gram43_right := by decide +kernel

def box21110_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram43_right.bind (run row21110Orientation.signs 9 0x845365438532827154105321502171203210))).map Grid.toRows)
def box21110_11_gram45_run0 : Option (Grid 12) := box21110_11_gram45_run0Rows.map Grid.ofRows
theorem box21110_11_gram45_run0_eq : (box21110_11_gram43_right.bind (run row21110Orientation.signs 9 0x845365438532827154105321502171203210)) = box21110_11_gram45_run0 := by decide +kernel

theorem box21110_11_gram45_run : box21110_11_gram43_right.bind (run row21110Orientation.signs 9 0x845365438532827154105321502171203210) = box21110_11_gram45_run0 :=
  box21110_11_gram45_run0_eq

def box21110_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram45_run0 0 0 0 7 (198270075927551) false).map Grid.toRows)
def box21110_11_gram45_left : Option (Grid 12) := box21110_11_gram45_leftRows.map Grid.ofRows
theorem box21110_11_gram45_left_eq : splitChild? row21110Orientation.signs box21110_11_gram45_run0 0 0 0 7 (198270075927551) false = box21110_11_gram45_left := by decide +kernel

def box21110_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram45_run0 0 0 0 7 (198270075927551) true).map Grid.toRows)
def box21110_11_gram45_right : Option (Grid 12) := box21110_11_gram45_rightRows.map Grid.ofRows
theorem box21110_11_gram45_right_eq : splitChild? row21110Orientation.signs box21110_11_gram45_run0 0 0 0 7 (198270075927551) true = box21110_11_gram45_right := by decide +kernel

def box21110_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_11_gram28_right.bind (run row21110Orientation.signs 11 0x65402130541032105021213032108471213071203210))).map Grid.toRows)
def box21110_11_gram56_run0 : Option (Grid 12) := box21110_11_gram56_run0Rows.map Grid.ofRows
theorem box21110_11_gram56_run0_eq : (box21110_11_gram28_right.bind (run row21110Orientation.signs 11 0x65402130541032105021213032108471213071203210)) = box21110_11_gram56_run0 := by decide +kernel

theorem box21110_11_gram56_run : box21110_11_gram28_right.bind (run row21110Orientation.signs 11 0x65402130541032105021213032108471213071203210) = box21110_11_gram56_run0 :=
  box21110_11_gram56_run0_eq

def box21110_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram56_run0 0 0 0 7 (188319037833396) false).map Grid.toRows)
def box21110_11_gram56_left : Option (Grid 12) := box21110_11_gram56_leftRows.map Grid.ofRows
theorem box21110_11_gram56_left_eq : splitChild? row21110Orientation.signs box21110_11_gram56_run0 0 0 0 7 (188319037833396) false = box21110_11_gram56_left := by decide +kernel

def box21110_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_11_gram56_run0 0 0 0 7 (188319037833396) true).map Grid.toRows)
def box21110_11_gram56_right : Option (Grid 12) := box21110_11_gram56_rightRows.map Grid.ofRows
theorem box21110_11_gram56_right_eq : splitChild? row21110Orientation.signs box21110_11_gram56_run0 0 0 0 7 (188319037833396) true = box21110_11_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
