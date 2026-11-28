module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30396_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30396_13_start : Option (Grid 12) := box30396_13_startRows.map Grid.ofRows
theorem box30396_13_start_eq : (some (angleStart row30396Pattern row30396Cuts (209329421742506, 209698857649439))) = box30396_13_start := by decide +kernel

def box30396_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_13_start.bind (run row30396Orientation.signs 10 0x603232606032a08172b9b69782957263a0637063))).map Grid.toRows)
def box30396_13_gram0_run0 : Option (Grid 12) := box30396_13_gram0_run0Rows.map Grid.ofRows
theorem box30396_13_gram0_run0_eq : (box30396_13_start.bind (run row30396Orientation.signs 10 0x603232606032a08172b9b69782957263a0637063)) = box30396_13_gram0_run0 := by decide +kernel

theorem box30396_13_gram0_run : box30396_13_start.bind (run row30396Orientation.signs 10 0x603232606032a08172b9b69782957263a0637063) = box30396_13_gram0_run0 :=
  box30396_13_gram0_run0_eq

def box30396_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram0_run0 0 0 0 6 (70909893250011) false).map Grid.toRows)
def box30396_13_gram0_left : Option (Grid 12) := box30396_13_gram0_leftRows.map Grid.ofRows
theorem box30396_13_gram0_left_eq : splitChild? row30396Orientation.signs box30396_13_gram0_run0 0 0 0 6 (70909893250011) false = box30396_13_gram0_left := by decide +kernel

def box30396_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram0_run0 0 0 0 6 (70909893250011) true).map Grid.toRows)
def box30396_13_gram0_right : Option (Grid 12) := box30396_13_gram0_rightRows.map Grid.ofRows
theorem box30396_13_gram0_right_eq : splitChild? row30396Orientation.signs box30396_13_gram0_run0 0 0 0 6 (70909893250011) true = box30396_13_gram0_right := by decide +kernel

def box30396_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_13_gram0_left.bind (run row30396Orientation.signs 2 0x90866120))).map Grid.toRows)
def box30396_13_gram1_run0 : Option (Grid 12) := box30396_13_gram1_run0Rows.map Grid.ofRows
theorem box30396_13_gram1_run0_eq : (box30396_13_gram0_left.bind (run row30396Orientation.signs 2 0x90866120)) = box30396_13_gram1_run0 := by decide +kernel

theorem box30396_13_gram1_run : box30396_13_gram0_left.bind (run row30396Orientation.signs 2 0x90866120) = box30396_13_gram1_run0 :=
  box30396_13_gram1_run0_eq

def box30396_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram1_run0 0 0 0 6 (50393132601806) false).map Grid.toRows)
def box30396_13_gram1_left : Option (Grid 12) := box30396_13_gram1_leftRows.map Grid.ofRows
theorem box30396_13_gram1_left_eq : splitChild? row30396Orientation.signs box30396_13_gram1_run0 0 0 0 6 (50393132601806) false = box30396_13_gram1_left := by decide +kernel

def box30396_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram1_run0 0 0 0 6 (50393132601806) true).map Grid.toRows)
def box30396_13_gram1_right : Option (Grid 12) := box30396_13_gram1_rightRows.map Grid.ofRows
theorem box30396_13_gram1_right_eq : splitChild? row30396Orientation.signs box30396_13_gram1_run0 0 0 0 6 (50393132601806) true = box30396_13_gram1_right := by decide +kernel

def box30396_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_13_gram1_left.bind (run row30396Orientation.signs 2 0x61808063))).map Grid.toRows)
def box30396_13_gram2_run0 : Option (Grid 12) := box30396_13_gram2_run0Rows.map Grid.ofRows
theorem box30396_13_gram2_run0_eq : (box30396_13_gram1_left.bind (run row30396Orientation.signs 2 0x61808063)) = box30396_13_gram2_run0 := by decide +kernel

theorem box30396_13_gram2_run : box30396_13_gram1_left.bind (run row30396Orientation.signs 2 0x61808063) = box30396_13_gram2_run0 :=
  box30396_13_gram2_run0_eq

def box30396_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram2_run0 0 0 0 6 (40134752277704) false).map Grid.toRows)
def box30396_13_gram2_left : Option (Grid 12) := box30396_13_gram2_leftRows.map Grid.ofRows
theorem box30396_13_gram2_left_eq : splitChild? row30396Orientation.signs box30396_13_gram2_run0 0 0 0 6 (40134752277704) false = box30396_13_gram2_left := by decide +kernel

def box30396_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram2_run0 0 0 0 6 (40134752277704) true).map Grid.toRows)
def box30396_13_gram2_right : Option (Grid 12) := box30396_13_gram2_rightRows.map Grid.ofRows
theorem box30396_13_gram2_right_eq : splitChild? row30396Orientation.signs box30396_13_gram2_run0 0 0 0 6 (40134752277704) true = box30396_13_gram2_right := by decide +kernel

def box30396_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_13_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260))).map Grid.toRows)
def box30396_13_gram19_run0 : Option (Grid 12) := box30396_13_gram19_run0Rows.map Grid.ofRows
theorem box30396_13_gram19_run0_eq : (box30396_13_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260)) = box30396_13_gram19_run0 := by decide +kernel

theorem box30396_13_gram19_run : box30396_13_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260) = box30396_13_gram19_run0 :=
  box30396_13_gram19_run0_eq

def box30396_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram19_run0 0 0 0 6 (60651512925908) false).map Grid.toRows)
def box30396_13_gram19_left : Option (Grid 12) := box30396_13_gram19_leftRows.map Grid.ofRows
theorem box30396_13_gram19_left_eq : splitChild? row30396Orientation.signs box30396_13_gram19_run0 0 0 0 6 (60651512925908) false = box30396_13_gram19_left := by decide +kernel

def box30396_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_13_gram19_run0 0 0 0 6 (60651512925908) true).map Grid.toRows)
def box30396_13_gram19_right : Option (Grid 12) := box30396_13_gram19_rightRows.map Grid.ofRows
theorem box30396_13_gram19_right_eq : splitChild? row30396Orientation.signs box30396_13_gram19_run0 0 0 0 6 (60651512925908) true = box30396_13_gram19_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
