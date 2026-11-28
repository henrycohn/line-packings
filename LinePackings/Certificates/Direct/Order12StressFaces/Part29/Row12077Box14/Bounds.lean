module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12077_14_start : Option (Grid 12) := box12077_14_startRows.map Grid.ofRows
theorem box12077_14_start_eq : (some (angleStart row12077Pattern row12077Cuts (208959985835573, 209329421742506))) = box12077_14_start := by decide +kernel

def box12077_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_start.bind (run row12077Orientation.signs 17 0x613021306032326082b993b853b8b598b3964296a8958295b083b263726365926032))).map Grid.toRows)
def box12077_14_gram0_run0 : Option (Grid 12) := box12077_14_gram0_run0Rows.map Grid.ofRows
theorem box12077_14_gram0_run0_eq : (box12077_14_start.bind (run row12077Orientation.signs 17 0x613021306032326082b993b853b8b598b3964296a8958295b083b263726365926032)) = box12077_14_gram0_run0 := by decide +kernel

theorem box12077_14_gram0_run : box12077_14_start.bind (run row12077Orientation.signs 17 0x613021306032326082b993b853b8b598b3964296a8958295b083b263726365926032) = box12077_14_gram0_run0 :=
  box12077_14_gram0_run0_eq

def box12077_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram0_run0 0 0 10 11 (-119053892000608) false).map Grid.toRows)
def box12077_14_gram0_left : Option (Grid 12) := box12077_14_gram0_leftRows.map Grid.ofRows
theorem box12077_14_gram0_left_eq : splitChild? row12077Orientation.signs box12077_14_gram0_run0 0 0 10 11 (-119053892000608) false = box12077_14_gram0_left := by decide +kernel

def box12077_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram0_run0 0 0 10 11 (-119053892000608) true).map Grid.toRows)
def box12077_14_gram0_right : Option (Grid 12) := box12077_14_gram0_rightRows.map Grid.ofRows
theorem box12077_14_gram0_right_eq : splitChild? row12077Orientation.signs box12077_14_gram0_run0 0 0 10 11 (-119053892000608) true = box12077_14_gram0_right := by decide +kernel

def box12077_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7))).map Grid.toRows)
def box12077_14_gram1_run0 : Option (Grid 12) := box12077_14_gram1_run0Rows.map Grid.ofRows
theorem box12077_14_gram1_run0_eq : (box12077_14_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7)) = box12077_14_gram1_run0 := by decide +kernel

theorem box12077_14_gram1_run : box12077_14_gram0_left.bind (run row12077Orientation.signs 1 0xa3b7) = box12077_14_gram1_run0 :=
  box12077_14_gram1_run0_eq

def box12077_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram1_run0 0 0 8 10 (-115280204358798) false).map Grid.toRows)
def box12077_14_gram1_left : Option (Grid 12) := box12077_14_gram1_leftRows.map Grid.ofRows
theorem box12077_14_gram1_left_eq : splitChild? row12077Orientation.signs box12077_14_gram1_run0 0 0 8 10 (-115280204358798) false = box12077_14_gram1_left := by decide +kernel

def box12077_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram1_run0 0 0 8 10 (-115280204358798) true).map Grid.toRows)
def box12077_14_gram1_right : Option (Grid 12) := box12077_14_gram1_rightRows.map Grid.ofRows
theorem box12077_14_gram1_right_eq : splitChild? row12077Orientation.signs box12077_14_gram1_run0 0 0 8 10 (-115280204358798) true = box12077_14_gram1_right := by decide +kernel

theorem box12077_14_gram21_run : box12077_14_gram1_right.bind (run row12077Orientation.signs 0 0x0) = box12077_14_gram1_right :=
  run_from_zero row12077Orientation.signs 0 box12077_14_gram1_right

def box12077_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram1_right 0 0 10 11 (-164191656871557) false).map Grid.toRows)
def box12077_14_gram21_left : Option (Grid 12) := box12077_14_gram21_leftRows.map Grid.ofRows
theorem box12077_14_gram21_left_eq : splitChild? row12077Orientation.signs box12077_14_gram1_right 0 0 10 11 (-164191656871557) false = box12077_14_gram21_left := by decide +kernel

def box12077_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram1_right 0 0 10 11 (-164191656871557) true).map Grid.toRows)
def box12077_14_gram21_right : Option (Grid 12) := box12077_14_gram21_rightRows.map Grid.ofRows
theorem box12077_14_gram21_right_eq : splitChild? row12077Orientation.signs box12077_14_gram1_right 0 0 10 11 (-164191656871557) true = box12077_14_gram21_right := by decide +kernel

def box12077_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_14_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9))).map Grid.toRows)
def box12077_14_gram92_run0 : Option (Grid 12) := box12077_14_gram92_run0Rows.map Grid.ofRows
theorem box12077_14_gram92_run0_eq : (box12077_14_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9)) = box12077_14_gram92_run0 := by decide +kernel

theorem box12077_14_gram92_run : box12077_14_gram0_right.bind (run row12077Orientation.signs 1 0xa8b9) = box12077_14_gram92_run0 :=
  box12077_14_gram92_run0_eq

def box12077_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram92_run0 0 0 8 10 (-108397485035406) false).map Grid.toRows)
def box12077_14_gram92_left : Option (Grid 12) := box12077_14_gram92_leftRows.map Grid.ofRows
theorem box12077_14_gram92_left_eq : splitChild? row12077Orientation.signs box12077_14_gram92_run0 0 0 8 10 (-108397485035406) false = box12077_14_gram92_left := by decide +kernel

def box12077_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_14_gram92_run0 0 0 8 10 (-108397485035406) true).map Grid.toRows)
def box12077_14_gram92_right : Option (Grid 12) := box12077_14_gram92_rightRows.map Grid.ofRows
theorem box12077_14_gram92_right_eq : splitChild? row12077Orientation.signs box12077_14_gram92_run0 0 0 8 10 (-108397485035406) true = box12077_14_gram92_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
