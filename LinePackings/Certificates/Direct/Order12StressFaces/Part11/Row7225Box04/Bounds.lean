module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box7225_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box7225_4_start : Option (Grid 12) := box7225_4_startRows.map Grid.ofRows
theorem box7225_4_start_eq : (some (angleStart row7225Pattern row7225Cuts (205265626766245, 205635062673177))) = box7225_4_start := by decide +kernel

def box7225_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_start.bind (run row7225Orientation.signs 12 0x326121303210506232612130b586b0837263658232614031))).map Grid.toRows)
def box7225_4_gram0_run0 : Option (Grid 12) := box7225_4_gram0_run0Rows.map Grid.ofRows
theorem box7225_4_gram0_run0_eq : (box7225_4_start.bind (run row7225Orientation.signs 12 0x326121303210506232612130b586b0837263658232614031)) = box7225_4_gram0_run0 := by decide +kernel

theorem box7225_4_gram0_run : box7225_4_start.bind (run row7225Orientation.signs 12 0x326121303210506232612130b586b0837263658232614031) = box7225_4_gram0_run0 :=
  box7225_4_gram0_run0_eq

def box7225_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram0_run0 0 0 3 5 (-111770001300544) false).map Grid.toRows)
def box7225_4_gram0_left : Option (Grid 12) := box7225_4_gram0_leftRows.map Grid.ofRows
theorem box7225_4_gram0_left_eq : splitChild? row7225Orientation.signs box7225_4_gram0_run0 0 0 3 5 (-111770001300544) false = box7225_4_gram0_left := by decide +kernel

def box7225_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram0_run0 0 0 3 5 (-111770001300544) true).map Grid.toRows)
def box7225_4_gram0_right : Option (Grid 12) := box7225_4_gram0_rightRows.map Grid.ofRows
theorem box7225_4_gram0_right_eq : splitChild? row7225Orientation.signs box7225_4_gram0_run0 0 0 3 5 (-111770001300544) true = box7225_4_gram0_right := by decide +kernel

def box7225_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_4_gram0_right.bind (run row7225Orientation.signs 20 0x32108261726121303210b28682613261213032103261213032108265326121303210326121303210))).map Grid.toRows)
def box7225_4_gram2_run0 : Option (Grid 12) := box7225_4_gram2_run0Rows.map Grid.ofRows
theorem box7225_4_gram2_run0_eq : (box7225_4_gram0_right.bind (run row7225Orientation.signs 20 0x32108261726121303210b28682613261213032103261213032108265326121303210326121303210)) = box7225_4_gram2_run0 := by decide +kernel

theorem box7225_4_gram2_run : box7225_4_gram0_right.bind (run row7225Orientation.signs 20 0x32108261726121303210b28682613261213032103261213032108265326121303210326121303210) = box7225_4_gram2_run0 :=
  box7225_4_gram2_run0_eq

def box7225_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram2_run0 0 0 3 10 (-109656843957217) false).map Grid.toRows)
def box7225_4_gram2_left : Option (Grid 12) := box7225_4_gram2_leftRows.map Grid.ofRows
theorem box7225_4_gram2_left_eq : splitChild? row7225Orientation.signs box7225_4_gram2_run0 0 0 3 10 (-109656843957217) false = box7225_4_gram2_left := by decide +kernel

def box7225_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_4_gram2_run0 0 0 3 10 (-109656843957217) true).map Grid.toRows)
def box7225_4_gram2_right : Option (Grid 12) := box7225_4_gram2_rightRows.map Grid.ofRows
theorem box7225_4_gram2_right_eq : splitChild? row7225Orientation.signs box7225_4_gram2_run0 0 0 3 10 (-109656843957217) true = box7225_4_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
