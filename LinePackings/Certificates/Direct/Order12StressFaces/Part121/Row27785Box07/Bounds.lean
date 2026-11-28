module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27785_7_start : Option (Grid 12) := box27785_7_startRows.map Grid.ofRows
theorem box27785_7_start_eq : (some (angleStart row27785Pattern row27785Cuts (206373934487043, 206743370393976))) = box27785_7_start := by decide +kernel

def box27785_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_start.bind (run row27785Orientation.signs 12 0x76b221303210b27676b284302130321064b7827143902130))).map Grid.toRows)
def box27785_7_gram0_run0 : Option (Grid 12) := box27785_7_gram0_run0Rows.map Grid.ofRows
theorem box27785_7_gram0_run0_eq : (box27785_7_start.bind (run row27785Orientation.signs 12 0x76b221303210b27676b284302130321064b7827143902130)) = box27785_7_gram0_run0 := by decide +kernel

theorem box27785_7_gram0_run : box27785_7_start.bind (run row27785Orientation.signs 12 0x76b221303210b27676b284302130321064b7827143902130) = box27785_7_gram0_run0 :=
  box27785_7_gram0_run0_eq

def box27785_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram0_run0 0 0 4 8 (-107661049127536) false).map Grid.toRows)
def box27785_7_gram0_left : Option (Grid 12) := box27785_7_gram0_leftRows.map Grid.ofRows
theorem box27785_7_gram0_left_eq : splitChild? row27785Orientation.signs box27785_7_gram0_run0 0 0 4 8 (-107661049127536) false = box27785_7_gram0_left := by decide +kernel

def box27785_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram0_run0 0 0 4 8 (-107661049127536) true).map Grid.toRows)
def box27785_7_gram0_right : Option (Grid 12) := box27785_7_gram0_rightRows.map Grid.ofRows
theorem box27785_7_gram0_right_eq : splitChild? row27785Orientation.signs box27785_7_gram0_run0 0 0 4 8 (-107661049127536) true = box27785_7_gram0_right := by decide +kernel

theorem box27785_7_gram10_run : box27785_7_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_7_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_7_gram0_right

def box27785_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram0_right 0 0 3 4 (125622403647249) false).map Grid.toRows)
def box27785_7_gram10_left : Option (Grid 12) := box27785_7_gram10_leftRows.map Grid.ofRows
theorem box27785_7_gram10_left_eq : splitChild? row27785Orientation.signs box27785_7_gram0_right 0 0 3 4 (125622403647249) false = box27785_7_gram10_left := by decide +kernel

def box27785_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram0_right 0 0 3 4 (125622403647249) true).map Grid.toRows)
def box27785_7_gram10_right : Option (Grid 12) := box27785_7_gram10_rightRows.map Grid.ofRows
theorem box27785_7_gram10_right_eq : splitChild? row27785Orientation.signs box27785_7_gram0_right 0 0 3 4 (125622403647249) true = box27785_7_gram10_right := by decide +kernel

def box27785_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram10_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
def box27785_7_gram11_run0 : Option (Grid 12) := box27785_7_gram11_run0Rows.map Grid.ofRows
theorem box27785_7_gram11_run0_eq : (box27785_7_gram10_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_7_gram11_run0 := by decide +kernel

theorem box27785_7_gram11_run : box27785_7_gram10_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_7_gram11_run0 :=
  box27785_7_gram11_run0_eq

def box27785_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram11_run0 0 0 4 8 (-64403825300158) false).map Grid.toRows)
def box27785_7_gram11_left : Option (Grid 12) := box27785_7_gram11_leftRows.map Grid.ofRows
theorem box27785_7_gram11_left_eq : splitChild? row27785Orientation.signs box27785_7_gram11_run0 0 0 4 8 (-64403825300158) false = box27785_7_gram11_left := by decide +kernel

def box27785_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram11_run0 0 0 4 8 (-64403825300158) true).map Grid.toRows)
def box27785_7_gram11_right : Option (Grid 12) := box27785_7_gram11_rightRows.map Grid.ofRows
theorem box27785_7_gram11_right_eq : splitChild? row27785Orientation.signs box27785_7_gram11_run0 0 0 4 8 (-64403825300158) true = box27785_7_gram11_right := by decide +kernel

theorem box27785_7_gram12_run : box27785_7_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_7_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_7_gram11_left

def box27785_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram11_left 0 0 3 4 (85818621624834) false).map Grid.toRows)
def box27785_7_gram12_left : Option (Grid 12) := box27785_7_gram12_leftRows.map Grid.ofRows
theorem box27785_7_gram12_left_eq : splitChild? row27785Orientation.signs box27785_7_gram11_left 0 0 3 4 (85818621624834) false = box27785_7_gram12_left := by decide +kernel

def box27785_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram11_left 0 0 3 4 (85818621624834) true).map Grid.toRows)
def box27785_7_gram12_right : Option (Grid 12) := box27785_7_gram12_rightRows.map Grid.ofRows
theorem box27785_7_gram12_right_eq : splitChild? row27785Orientation.signs box27785_7_gram11_left 0 0 3 4 (85818621624834) true = box27785_7_gram12_right := by decide +kernel

def box27785_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143))).map Grid.toRows)
def box27785_7_gram18_run0 : Option (Grid 12) := box27785_7_gram18_run0Rows.map Grid.ofRows
theorem box27785_7_gram18_run0_eq : (box27785_7_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143)) = box27785_7_gram18_run0 := by decide +kernel

theorem box27785_7_gram18_run : box27785_7_gram12_right.bind (run row27785Orientation.signs 3 0xb193b3849143) = box27785_7_gram18_run0 :=
  box27785_7_gram18_run0_eq

def box27785_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram18_run0 0 0 4 8 (-86032437213847) false).map Grid.toRows)
def box27785_7_gram18_left : Option (Grid 12) := box27785_7_gram18_leftRows.map Grid.ofRows
theorem box27785_7_gram18_left_eq : splitChild? row27785Orientation.signs box27785_7_gram18_run0 0 0 4 8 (-86032437213847) false = box27785_7_gram18_left := by decide +kernel

def box27785_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram18_run0 0 0 4 8 (-86032437213847) true).map Grid.toRows)
def box27785_7_gram18_right : Option (Grid 12) := box27785_7_gram18_rightRows.map Grid.ofRows
theorem box27785_7_gram18_right_eq : splitChild? row27785Orientation.signs box27785_7_gram18_run0 0 0 4 8 (-86032437213847) true = box27785_7_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
