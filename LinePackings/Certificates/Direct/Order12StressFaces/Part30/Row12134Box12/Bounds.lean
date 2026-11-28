module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12134_12_start : Option (Grid 12) := box12134_12_startRows.map Grid.ofRows
theorem box12134_12_start_eq : (some (angleStart row12134Pattern row12134Cuts (208221114021707, 208590549928640))) = box12134_12_start := by decide +kernel

def box12134_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_12_start.bind (run row12134Orientation.signs 15 0xb89565b22130321095b840312130321096b586b592b5b765437121303210))).map Grid.toRows)
def box12134_12_gram0_run0 : Option (Grid 12) := box12134_12_gram0_run0Rows.map Grid.ofRows
theorem box12134_12_gram0_run0_eq : (box12134_12_start.bind (run row12134Orientation.signs 15 0xb89565b22130321095b840312130321096b586b592b5b765437121303210)) = box12134_12_gram0_run0 := by decide +kernel

theorem box12134_12_gram0_run : box12134_12_start.bind (run row12134Orientation.signs 15 0xb89565b22130321095b840312130321096b586b592b5b765437121303210) = box12134_12_gram0_run0 :=
  box12134_12_gram0_run0_eq

def box12134_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_run0 0 0 3 9 (117589355706549) false).map Grid.toRows)
def box12134_12_gram0_left : Option (Grid 12) := box12134_12_gram0_leftRows.map Grid.ofRows
theorem box12134_12_gram0_left_eq : splitChild? row12134Orientation.signs box12134_12_gram0_run0 0 0 3 9 (117589355706549) false = box12134_12_gram0_left := by decide +kernel

def box12134_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_run0 0 0 3 9 (117589355706549) true).map Grid.toRows)
def box12134_12_gram0_right : Option (Grid 12) := box12134_12_gram0_rightRows.map Grid.ofRows
theorem box12134_12_gram0_right_eq : splitChild? row12134Orientation.signs box12134_12_gram0_run0 0 0 3 9 (117589355706549) true = box12134_12_gram0_right := by decide +kernel

theorem box12134_12_gram1_run : box12134_12_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram0_left

def box12134_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_left 0 0 3 10 (-117589355706549) false).map Grid.toRows)
def box12134_12_gram1_left : Option (Grid 12) := box12134_12_gram1_leftRows.map Grid.ofRows
theorem box12134_12_gram1_left_eq : splitChild? row12134Orientation.signs box12134_12_gram0_left 0 0 3 10 (-117589355706549) false = box12134_12_gram1_left := by decide +kernel

def box12134_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_left 0 0 3 10 (-117589355706549) true).map Grid.toRows)
def box12134_12_gram1_right : Option (Grid 12) := box12134_12_gram1_rightRows.map Grid.ofRows
theorem box12134_12_gram1_right_eq : splitChild? row12134Orientation.signs box12134_12_gram0_left 0 0 3 10 (-117589355706549) true = box12134_12_gram1_right := by decide +kernel

theorem box12134_12_gram33_run : box12134_12_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram1_right

def box12134_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram1_right 0 0 9 10 (117589355706549) false).map Grid.toRows)
def box12134_12_gram33_left : Option (Grid 12) := box12134_12_gram33_leftRows.map Grid.ofRows
theorem box12134_12_gram33_left_eq : splitChild? row12134Orientation.signs box12134_12_gram1_right 0 0 9 10 (117589355706549) false = box12134_12_gram33_left := by decide +kernel

def box12134_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram1_right 0 0 9 10 (117589355706549) true).map Grid.toRows)
def box12134_12_gram33_right : Option (Grid 12) := box12134_12_gram33_rightRows.map Grid.ofRows
theorem box12134_12_gram33_right_eq : splitChild? row12134Orientation.signs box12134_12_gram1_right 0 0 9 10 (117589355706549) true = box12134_12_gram33_right := by decide +kernel

theorem box12134_12_gram112_run : box12134_12_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram0_right

def box12134_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_right 0 0 3 10 (-117589355706549) false).map Grid.toRows)
def box12134_12_gram112_left : Option (Grid 12) := box12134_12_gram112_leftRows.map Grid.ofRows
theorem box12134_12_gram112_left_eq : splitChild? row12134Orientation.signs box12134_12_gram0_right 0 0 3 10 (-117589355706549) false = box12134_12_gram112_left := by decide +kernel

def box12134_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram0_right 0 0 3 10 (-117589355706549) true).map Grid.toRows)
def box12134_12_gram112_right : Option (Grid 12) := box12134_12_gram112_rightRows.map Grid.ofRows
theorem box12134_12_gram112_right_eq : splitChild? row12134Orientation.signs box12134_12_gram0_right 0 0 3 10 (-117589355706549) true = box12134_12_gram112_right := by decide +kernel

theorem box12134_12_gram148_run : box12134_12_gram112_right.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram112_right :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram112_right

def box12134_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram112_right 0 0 9 10 (117589355706549) false).map Grid.toRows)
def box12134_12_gram148_left : Option (Grid 12) := box12134_12_gram148_leftRows.map Grid.ofRows
theorem box12134_12_gram148_left_eq : splitChild? row12134Orientation.signs box12134_12_gram112_right 0 0 9 10 (117589355706549) false = box12134_12_gram148_left := by decide +kernel

def box12134_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram112_right 0 0 9 10 (117589355706549) true).map Grid.toRows)
def box12134_12_gram148_right : Option (Grid 12) := box12134_12_gram148_rightRows.map Grid.ofRows
theorem box12134_12_gram148_right_eq : splitChild? row12134Orientation.signs box12134_12_gram112_right 0 0 9 10 (117589355706549) true = box12134_12_gram148_right := by decide +kernel

theorem box12134_12_gram149_run : box12134_12_gram148_left.bind (run row12134Orientation.signs 0 0x0) = box12134_12_gram148_left :=
  run_from_zero row12134Orientation.signs 0 box12134_12_gram148_left

def box12134_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram148_left 0 0 3 9 (163089952817594) false).map Grid.toRows)
def box12134_12_gram149_left : Option (Grid 12) := box12134_12_gram149_leftRows.map Grid.ofRows
theorem box12134_12_gram149_left_eq : splitChild? row12134Orientation.signs box12134_12_gram148_left 0 0 3 9 (163089952817594) false = box12134_12_gram149_left := by decide +kernel

def box12134_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_12_gram148_left 0 0 3 9 (163089952817594) true).map Grid.toRows)
def box12134_12_gram149_right : Option (Grid 12) := box12134_12_gram149_rightRows.map Grid.ofRows
theorem box12134_12_gram149_right_eq : splitChild? row12134Orientation.signs box12134_12_gram148_left 0 0 3 9 (163089952817594) true = box12134_12_gram149_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
