module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21981_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21981_8_start : Option (Grid 12) := box21981_8_startRows.map Grid.ofRows
theorem box21981_8_start_eq : (some (angleStart row21981Pattern row21981Cuts (208590549928640, 208959985835573))) = box21981_8_start := by decide +kernel

def box21981_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_8_start.bind (run row21981Orientation.signs 3 0x738594602130))).map Grid.toRows)
def box21981_8_gram0_run0 : Option (Grid 12) := box21981_8_gram0_run0Rows.map Grid.ofRows
theorem box21981_8_gram0_run0_eq : (box21981_8_start.bind (run row21981Orientation.signs 3 0x738594602130)) = box21981_8_gram0_run0 := by decide +kernel

theorem box21981_8_gram0_run : box21981_8_start.bind (run row21981Orientation.signs 3 0x738594602130) = box21981_8_gram0_run0 :=
  box21981_8_gram0_run0_eq

def box21981_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_8_gram0_run0 0 0 0 7 (135426965260179) false).map Grid.toRows)
def box21981_8_gram0_left : Option (Grid 12) := box21981_8_gram0_leftRows.map Grid.ofRows
theorem box21981_8_gram0_left_eq : splitChild? row21981Orientation.signs box21981_8_gram0_run0 0 0 0 7 (135426965260179) false = box21981_8_gram0_left := by decide +kernel

def box21981_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_8_gram0_run0 0 0 0 7 (135426965260179) true).map Grid.toRows)
def box21981_8_gram0_right : Option (Grid 12) := box21981_8_gram0_rightRows.map Grid.ofRows
theorem box21981_8_gram0_right_eq : splitChild? row21981Orientation.signs box21981_8_gram0_run0 0 0 0 7 (135426965260179) true = box21981_8_gram0_right := by decide +kernel

def box21981_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_8_gram0_right.bind (run row21981Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
def box21981_8_gram2_run0 : Option (Grid 12) := box21981_8_gram2_run0Rows.map Grid.ofRows
theorem box21981_8_gram2_run0_eq : (box21981_8_gram0_right.bind (run row21981Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21981_8_gram2_run0 := by decide +kernel

theorem box21981_8_gram2_run : box21981_8_gram0_right.bind (run row21981Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21981_8_gram2_run0 :=
  box21981_8_gram2_run0_eq

def box21981_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_8_gram2_run0 0 0 0 7 (172193475547876) false).map Grid.toRows)
def box21981_8_gram2_left : Option (Grid 12) := box21981_8_gram2_leftRows.map Grid.ofRows
theorem box21981_8_gram2_left_eq : splitChild? row21981Orientation.signs box21981_8_gram2_run0 0 0 0 7 (172193475547876) false = box21981_8_gram2_left := by decide +kernel

def box21981_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_8_gram2_run0 0 0 0 7 (172193475547876) true).map Grid.toRows)
def box21981_8_gram2_right : Option (Grid 12) := box21981_8_gram2_rightRows.map Grid.ofRows
theorem box21981_8_gram2_right_eq : splitChild? row21981Orientation.signs box21981_8_gram2_run0 0 0 0 7 (172193475547876) true = box21981_8_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
