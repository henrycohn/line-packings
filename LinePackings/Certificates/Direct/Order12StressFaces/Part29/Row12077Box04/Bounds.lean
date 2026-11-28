module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box12077_4_start : Option (Grid 12) := box12077_4_startRows.map Grid.ofRows
theorem box12077_4_start_eq : (some (angleStart row12077Pattern row12077Cuts (205265626766245, 205635062673177))) = box12077_4_start := by decide +kernel

def box12077_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_4_start.bind (run row12077Orientation.signs 14 0x6130213060323260603293b853b8b59842968295b083726365924031))).map Grid.toRows)
def box12077_4_gram0_run0 : Option (Grid 12) := box12077_4_gram0_run0Rows.map Grid.ofRows
theorem box12077_4_gram0_run0_eq : (box12077_4_start.bind (run row12077Orientation.signs 14 0x6130213060323260603293b853b8b59842968295b083726365924031)) = box12077_4_gram0_run0 := by decide +kernel

theorem box12077_4_gram0_run : box12077_4_start.bind (run row12077Orientation.signs 14 0x6130213060323260603293b853b8b59842968295b083726365924031) = box12077_4_gram0_run0 :=
  box12077_4_gram0_run0_eq

def box12077_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram0_run0 0 0 8 10 (-111770001300544) false).map Grid.toRows)
def box12077_4_gram0_left : Option (Grid 12) := box12077_4_gram0_leftRows.map Grid.ofRows
theorem box12077_4_gram0_left_eq : splitChild? row12077Orientation.signs box12077_4_gram0_run0 0 0 8 10 (-111770001300544) false = box12077_4_gram0_left := by decide +kernel

def box12077_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram0_run0 0 0 8 10 (-111770001300544) true).map Grid.toRows)
def box12077_4_gram0_right : Option (Grid 12) := box12077_4_gram0_rightRows.map Grid.ofRows
theorem box12077_4_gram0_right_eq : splitChild? row12077Orientation.signs box12077_4_gram0_run0 0 0 8 10 (-111770001300544) true = box12077_4_gram0_right := by decide +kernel

theorem box12077_4_gram14_run : box12077_4_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_4_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_4_gram0_right

def box12077_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram0_right 0 0 10 11 (-111770001300544) false).map Grid.toRows)
def box12077_4_gram14_left : Option (Grid 12) := box12077_4_gram14_leftRows.map Grid.ofRows
theorem box12077_4_gram14_left_eq : splitChild? row12077Orientation.signs box12077_4_gram0_right 0 0 10 11 (-111770001300544) false = box12077_4_gram14_left := by decide +kernel

def box12077_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_4_gram0_right 0 0 10 11 (-111770001300544) true).map Grid.toRows)
def box12077_4_gram14_right : Option (Grid 12) := box12077_4_gram14_rightRows.map Grid.ofRows
theorem box12077_4_gram14_right_eq : splitChild? row12077Orientation.signs box12077_4_gram0_right 0 0 10 11 (-111770001300544) true = box12077_4_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
