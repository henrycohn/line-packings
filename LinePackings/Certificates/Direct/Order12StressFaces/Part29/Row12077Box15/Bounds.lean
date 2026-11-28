module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12077_15_start : Option (Grid 12) := box12077_15_startRows.map Grid.ofRows
theorem box12077_15_start_eq : (some (angleStart row12077Pattern row12077Cuts (209329421742506, 209698857649439))) = box12077_15_start := by decide +kernel

def box12077_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_start.bind (run row12077Orientation.signs 16 0x2130603232606032326093b853b8b598b3964296a8958295b2637263b0636592))).map Grid.toRows)
def box12077_15_gram0_run0 : Option (Grid 12) := box12077_15_gram0_run0Rows.map Grid.ofRows
theorem box12077_15_gram0_run0_eq : (box12077_15_start.bind (run row12077Orientation.signs 16 0x2130603232606032326093b853b8b598b3964296a8958295b2637263b0636592)) = box12077_15_gram0_run0 := by decide +kernel

theorem box12077_15_gram0_run : box12077_15_start.bind (run row12077Orientation.signs 16 0x2130603232606032326093b853b8b598b3964296a8958295b2637263b0636592) = box12077_15_gram0_run0 :=
  box12077_15_gram0_run0_eq

def box12077_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_run0 0 0 10 11 (-119787614801521) false).map Grid.toRows)
def box12077_15_gram0_left : Option (Grid 12) := box12077_15_gram0_leftRows.map Grid.ofRows
theorem box12077_15_gram0_left_eq : splitChild? row12077Orientation.signs box12077_15_gram0_run0 0 0 10 11 (-119787614801521) false = box12077_15_gram0_left := by decide +kernel

def box12077_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_run0 0 0 10 11 (-119787614801521) true).map Grid.toRows)
def box12077_15_gram0_right : Option (Grid 12) := box12077_15_gram0_rightRows.map Grid.ofRows
theorem box12077_15_gram0_right_eq : splitChild? row12077Orientation.signs box12077_15_gram0_run0 0 0 10 11 (-119787614801521) true = box12077_15_gram0_right := by decide +kernel

theorem box12077_15_gram1_run : box12077_15_gram0_left.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram0_left :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram0_left

def box12077_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_left 0 0 8 10 (-115344141586572) false).map Grid.toRows)
def box12077_15_gram1_left : Option (Grid 12) := box12077_15_gram1_leftRows.map Grid.ofRows
theorem box12077_15_gram1_left_eq : splitChild? row12077Orientation.signs box12077_15_gram0_left 0 0 8 10 (-115344141586572) false = box12077_15_gram1_left := by decide +kernel

def box12077_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_left 0 0 8 10 (-115344141586572) true).map Grid.toRows)
def box12077_15_gram1_right : Option (Grid 12) := box12077_15_gram1_rightRows.map Grid.ofRows
theorem box12077_15_gram1_right_eq : splitChild? row12077Orientation.signs box12077_15_gram0_left 0 0 8 10 (-115344141586572) true = box12077_15_gram1_right := by decide +kernel

theorem box12077_15_gram25_run : box12077_15_gram1_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram1_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram1_right

def box12077_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram1_right 0 0 10 11 (-164743236225480) false).map Grid.toRows)
def box12077_15_gram25_left : Option (Grid 12) := box12077_15_gram25_leftRows.map Grid.ofRows
theorem box12077_15_gram25_left_eq : splitChild? row12077Orientation.signs box12077_15_gram1_right 0 0 10 11 (-164743236225480) false = box12077_15_gram25_left := by decide +kernel

def box12077_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram1_right 0 0 10 11 (-164743236225480) true).map Grid.toRows)
def box12077_15_gram25_right : Option (Grid 12) := box12077_15_gram25_rightRows.map Grid.ofRows
theorem box12077_15_gram25_right_eq : splitChild? row12077Orientation.signs box12077_15_gram1_right 0 0 10 11 (-164743236225480) true = box12077_15_gram25_right := by decide +kernel

theorem box12077_15_gram26_run : box12077_15_gram25_left.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram25_left :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram25_left

def box12077_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram25_left 0 0 8 10 (-72610256770087) false).map Grid.toRows)
def box12077_15_gram26_left : Option (Grid 12) := box12077_15_gram26_leftRows.map Grid.ofRows
theorem box12077_15_gram26_left_eq : splitChild? row12077Orientation.signs box12077_15_gram25_left 0 0 8 10 (-72610256770087) false = box12077_15_gram26_left := by decide +kernel

def box12077_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram25_left 0 0 8 10 (-72610256770087) true).map Grid.toRows)
def box12077_15_gram26_right : Option (Grid 12) := box12077_15_gram26_rightRows.map Grid.ofRows
theorem box12077_15_gram26_right_eq : splitChild? row12077Orientation.signs box12077_15_gram25_left 0 0 8 10 (-72610256770087) true = box12077_15_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
