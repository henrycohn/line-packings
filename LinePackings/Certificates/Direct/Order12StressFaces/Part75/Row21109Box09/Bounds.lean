module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21109_9_start : Option (Grid 12) := box21109_9_startRows.map Grid.ofRows
theorem box21109_9_start_eq : (some (angleStart row21109Pattern row21109Cuts (208221114021707, 208590549928640))) = box21109_9_start := by decide +kernel

def box21109_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_start.bind (run row21109Orientation.signs 31 0x8043548121303210845321535481213032108453215354812130541032102153543250212130321021532130748598758475904342603260634061406310))).map Grid.toRows)
def box21109_9_gram0_run0 : Option (Grid 12) := box21109_9_gram0_run0Rows.map Grid.ofRows
theorem box21109_9_gram0_run0_eq : (box21109_9_start.bind (run row21109Orientation.signs 31 0x8043548121303210845321535481213032108453215354812130541032102153543250212130321021532130748598758475904342603260634061406310)) = box21109_9_gram0_run0 := by decide +kernel

theorem box21109_9_gram0_run : box21109_9_start.bind (run row21109Orientation.signs 31 0x8043548121303210845321535481213032108453215354812130541032102153543250212130321021532130748598758475904342603260634061406310) = box21109_9_gram0_run0 :=
  box21109_9_gram0_run0_eq

def box21109_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram0_run0 0 0 0 7 (143043838958844) false).map Grid.toRows)
def box21109_9_gram0_left : Option (Grid 12) := box21109_9_gram0_leftRows.map Grid.ofRows
theorem box21109_9_gram0_left_eq : splitChild? row21109Orientation.signs box21109_9_gram0_run0 0 0 0 7 (143043838958844) false = box21109_9_gram0_left := by decide +kernel

def box21109_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram0_run0 0 0 0 7 (143043838958844) true).map Grid.toRows)
def box21109_9_gram0_right : Option (Grid 12) := box21109_9_gram0_rightRows.map Grid.ofRows
theorem box21109_9_gram0_right_eq : splitChild? row21109Orientation.signs box21109_9_gram0_run0 0 0 0 7 (143043838958844) true = box21109_9_gram0_right := by decide +kernel

theorem box21109_9_gram2_run : box21109_9_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_9_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_9_gram0_right

def box21109_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram0_right 0 0 1 2 (85844007672361) false).map Grid.toRows)
def box21109_9_gram2_left : Option (Grid 12) := box21109_9_gram2_leftRows.map Grid.ofRows
theorem box21109_9_gram2_left_eq : splitChild? row21109Orientation.signs box21109_9_gram0_right 0 0 1 2 (85844007672361) false = box21109_9_gram2_left := by decide +kernel

def box21109_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram0_right 0 0 1 2 (85844007672361) true).map Grid.toRows)
def box21109_9_gram2_right : Option (Grid 12) := box21109_9_gram2_rightRows.map Grid.ofRows
theorem box21109_9_gram2_right_eq : splitChild? row21109Orientation.signs box21109_9_gram0_right 0 0 1 2 (85844007672361) true = box21109_9_gram2_right := by decide +kernel

def box21109_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram2_left.bind (run row21109Orientation.signs 19 0x80438453a432541073852153532150213210215353213210a253215342315321321021535321))).map Grid.toRows)
def box21109_9_gram3_run0 : Option (Grid 12) := box21109_9_gram3_run0Rows.map Grid.ofRows
theorem box21109_9_gram3_run0_eq : (box21109_9_gram2_left.bind (run row21109Orientation.signs 19 0x80438453a432541073852153532150213210215353213210a253215342315321321021535321)) = box21109_9_gram3_run0 := by decide +kernel

theorem box21109_9_gram3_run : box21109_9_gram2_left.bind (run row21109Orientation.signs 19 0x80438453a432541073852153532150213210215353213210a253215342315321321021535321) = box21109_9_gram3_run0 :=
  box21109_9_gram3_run0_eq

def box21109_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram3_run0 0 0 0 7 (175817194443742) false).map Grid.toRows)
def box21109_9_gram3_left : Option (Grid 12) := box21109_9_gram3_leftRows.map Grid.ofRows
theorem box21109_9_gram3_left_eq : splitChild? row21109Orientation.signs box21109_9_gram3_run0 0 0 0 7 (175817194443742) false = box21109_9_gram3_left := by decide +kernel

def box21109_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram3_run0 0 0 0 7 (175817194443742) true).map Grid.toRows)
def box21109_9_gram3_right : Option (Grid 12) := box21109_9_gram3_rightRows.map Grid.ofRows
theorem box21109_9_gram3_right_eq : splitChild? row21109Orientation.signs box21109_9_gram3_run0 0 0 0 7 (175817194443742) true = box21109_9_gram3_right := by decide +kernel

def box21109_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_9_gram2_right.bind (run row21109Orientation.signs 11 0xa4326540213054103210532150212130321021303210))).map Grid.toRows)
def box21109_9_gram28_run0 : Option (Grid 12) := box21109_9_gram28_run0Rows.map Grid.ofRows
theorem box21109_9_gram28_run0_eq : (box21109_9_gram2_right.bind (run row21109Orientation.signs 11 0xa4326540213054103210532150212130321021303210)) = box21109_9_gram28_run0 := by decide +kernel

theorem box21109_9_gram28_run : box21109_9_gram2_right.bind (run row21109Orientation.signs 11 0xa4326540213054103210532150212130321021303210) = box21109_9_gram28_run0 :=
  box21109_9_gram28_run0_eq

def box21109_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram28_run0 0 0 0 7 (175817194443742) false).map Grid.toRows)
def box21109_9_gram28_left : Option (Grid 12) := box21109_9_gram28_leftRows.map Grid.ofRows
theorem box21109_9_gram28_left_eq : splitChild? row21109Orientation.signs box21109_9_gram28_run0 0 0 0 7 (175817194443742) false = box21109_9_gram28_left := by decide +kernel

def box21109_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_9_gram28_run0 0 0 0 7 (175817194443742) true).map Grid.toRows)
def box21109_9_gram28_right : Option (Grid 12) := box21109_9_gram28_rightRows.map Grid.ofRows
theorem box21109_9_gram28_right_eq : splitChild? row21109Orientation.signs box21109_9_gram28_run0 0 0 0 7 (175817194443742) true = box21109_9_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
