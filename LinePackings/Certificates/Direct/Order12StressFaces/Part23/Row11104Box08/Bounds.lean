module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11104_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11104_8_start : Option (Grid 12) := box11104_8_startRows.map Grid.ofRows
theorem box11104_8_start_eq : (some (angleStart row11104Pattern row11104Cuts (206743370393976, 207112806300908))) = box11104_8_start := by decide +kernel

def box11104_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_start.bind (run row11104Orientation.signs 3 0xa197a7b95142))).map Grid.toRows)
def box11104_8_gram0_run0 : Option (Grid 12) := box11104_8_gram0_run0Rows.map Grid.ofRows
theorem box11104_8_gram0_run0_eq : (box11104_8_start.bind (run row11104Orientation.signs 3 0xa197a7b95142)) = box11104_8_gram0_run0 := by decide +kernel

theorem box11104_8_gram0_run : box11104_8_start.bind (run row11104Orientation.signs 3 0xa197a7b95142) = box11104_8_gram0_run0 :=
  box11104_8_gram0_run0_eq

def box11104_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram0_run0 0 0 3 6 (112793390562147) false).map Grid.toRows)
def box11104_8_gram0_left : Option (Grid 12) := box11104_8_gram0_leftRows.map Grid.ofRows
theorem box11104_8_gram0_left_eq : splitChild? row11104Orientation.signs box11104_8_gram0_run0 0 0 3 6 (112793390562147) false = box11104_8_gram0_left := by decide +kernel

def box11104_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram0_run0 0 0 3 6 (112793390562147) true).map Grid.toRows)
def box11104_8_gram0_right : Option (Grid 12) := box11104_8_gram0_rightRows.map Grid.ofRows
theorem box11104_8_gram0_right_eq : splitChild? row11104Orientation.signs box11104_8_gram0_run0 0 0 3 6 (112793390562147) true = box11104_8_gram0_right := by decide +kernel

theorem box11104_8_gram1_run : box11104_8_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_8_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_8_gram0_left

def box11104_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram0_left 0 0 3 4 (102681399283098) false).map Grid.toRows)
def box11104_8_gram1_left : Option (Grid 12) := box11104_8_gram1_leftRows.map Grid.ofRows
theorem box11104_8_gram1_left_eq : splitChild? row11104Orientation.signs box11104_8_gram0_left 0 0 3 4 (102681399283098) false = box11104_8_gram1_left := by decide +kernel

def box11104_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram0_left 0 0 3 4 (102681399283098) true).map Grid.toRows)
def box11104_8_gram1_right : Option (Grid 12) := box11104_8_gram1_rightRows.map Grid.ofRows
theorem box11104_8_gram1_right_eq : splitChild? row11104Orientation.signs box11104_8_gram0_left 0 0 3 4 (102681399283098) true = box11104_8_gram1_right := by decide +kernel

def box11104_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_8_gram1_left.bind (run row11104Orientation.signs 2 0x32102140))).map Grid.toRows)
def box11104_8_gram2_run0 : Option (Grid 12) := box11104_8_gram2_run0Rows.map Grid.ofRows
theorem box11104_8_gram2_run0_eq : (box11104_8_gram1_left.bind (run row11104Orientation.signs 2 0x32102140)) = box11104_8_gram2_run0 := by decide +kernel

theorem box11104_8_gram2_run : box11104_8_gram1_left.bind (run row11104Orientation.signs 2 0x32102140) = box11104_8_gram2_run0 :=
  box11104_8_gram2_run0_eq

def box11104_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram2_run0 0 0 3 6 (67512212480119) false).map Grid.toRows)
def box11104_8_gram2_left : Option (Grid 12) := box11104_8_gram2_leftRows.map Grid.ofRows
theorem box11104_8_gram2_left_eq : splitChild? row11104Orientation.signs box11104_8_gram2_run0 0 0 3 6 (67512212480119) false = box11104_8_gram2_left := by decide +kernel

def box11104_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_8_gram2_run0 0 0 3 6 (67512212480119) true).map Grid.toRows)
def box11104_8_gram2_right : Option (Grid 12) := box11104_8_gram2_rightRows.map Grid.ofRows
theorem box11104_8_gram2_right_eq : splitChild? row11104Orientation.signs box11104_8_gram2_run0 0 0 3 6 (67512212480119) true = box11104_8_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
