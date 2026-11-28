module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21981_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21981_7_start : Option (Grid 12) := box21981_7_startRows.map Grid.ofRows
theorem box21981_7_start_eq : (some (angleStart row21981Pattern row21981Cuts (208221114021707, 208590549928640))) = box21981_7_start := by decide +kernel

def box21981_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_7_start.bind (run row21981Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321073852153946021303210))).map Grid.toRows)
def box21981_7_gram0_run0 : Option (Grid 12) := box21981_7_gram0_run0Rows.map Grid.ofRows
theorem box21981_7_gram0_run0_eq : (box21981_7_start.bind (run row21981Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321073852153946021303210)) = box21981_7_gram0_run0 := by decide +kernel

theorem box21981_7_gram0_run : box21981_7_start.bind (run row21981Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321073852153946021303210) = box21981_7_gram0_run0 :=
  box21981_7_gram0_run0_eq

def box21981_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_7_gram0_run0 0 0 0 7 (134566564109051) false).map Grid.toRows)
def box21981_7_gram0_left : Option (Grid 12) := box21981_7_gram0_leftRows.map Grid.ofRows
theorem box21981_7_gram0_left_eq : splitChild? row21981Orientation.signs box21981_7_gram0_run0 0 0 0 7 (134566564109051) false = box21981_7_gram0_left := by decide +kernel

def box21981_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_7_gram0_run0 0 0 0 7 (134566564109051) true).map Grid.toRows)
def box21981_7_gram0_right : Option (Grid 12) := box21981_7_gram0_rightRows.map Grid.ofRows
theorem box21981_7_gram0_right_eq : splitChild? row21981Orientation.signs box21981_7_gram0_run0 0 0 0 7 (134566564109051) true = box21981_7_gram0_right := by decide +kernel

theorem box21981_7_gram2_run : box21981_7_gram0_right.bind (run row21981Orientation.signs 0 0x0) = box21981_7_gram0_right :=
  run_from_zero row21981Orientation.signs 0 box21981_7_gram0_right

def box21981_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_7_gram0_right 0 0 0 7 (171578557018845) false).map Grid.toRows)
def box21981_7_gram2_left : Option (Grid 12) := box21981_7_gram2_leftRows.map Grid.ofRows
theorem box21981_7_gram2_left_eq : splitChild? row21981Orientation.signs box21981_7_gram0_right 0 0 0 7 (171578557018845) false = box21981_7_gram2_left := by decide +kernel

def box21981_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_7_gram0_right 0 0 0 7 (171578557018845) true).map Grid.toRows)
def box21981_7_gram2_right : Option (Grid 12) := box21981_7_gram2_rightRows.map Grid.ofRows
theorem box21981_7_gram2_right_eq : splitChild? row21981Orientation.signs box21981_7_gram0_right 0 0 0 7 (171578557018845) true = box21981_7_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
