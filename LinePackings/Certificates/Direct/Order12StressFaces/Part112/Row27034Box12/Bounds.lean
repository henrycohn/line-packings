module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27034_12_start : Option (Grid 12) := box27034_12_startRows.map Grid.ofRows
theorem box27034_12_start_eq : (some (angleStart row27034Pattern row27034Cuts (208221114021707, 208590549928640))) = box27034_12_start := by decide +kernel

def box27034_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051))).map Grid.toRows)
def box27034_12_gram0_run0 : Option (Grid 12) := box27034_12_gram0_run0Rows.map Grid.ofRows
theorem box27034_12_gram0_run0_eq : (box27034_12_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051)) = box27034_12_gram0_run0 := by decide +kernel

theorem box27034_12_gram0_run : box27034_12_start.bind (run row27034Orientation.signs 7 0x421032102130321021303210b051) = box27034_12_gram0_run0 :=
  box27034_12_gram0_run0_eq

def box27034_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_run0 0 0 0 11 (21879687275173) false).map Grid.toRows)
def box27034_12_gram0_left : Option (Grid 12) := box27034_12_gram0_leftRows.map Grid.ofRows
theorem box27034_12_gram0_left_eq : splitChild? row27034Orientation.signs box27034_12_gram0_run0 0 0 0 11 (21879687275173) false = box27034_12_gram0_left := by decide +kernel

def box27034_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_run0 0 0 0 11 (21879687275173) true).map Grid.toRows)
def box27034_12_gram0_right : Option (Grid 12) := box27034_12_gram0_rightRows.map Grid.ofRows
theorem box27034_12_gram0_right_eq : splitChild? row27034Orientation.signs box27034_12_gram0_run0 0 0 0 11 (21879687275173) true = box27034_12_gram0_right := by decide +kernel

theorem box27034_12_gram1_run : box27034_12_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram0_left

def box27034_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_left 0 0 0 11 (-71475744051561) false).map Grid.toRows)
def box27034_12_gram1_left : Option (Grid 12) := box27034_12_gram1_leftRows.map Grid.ofRows
theorem box27034_12_gram1_left_eq : splitChild? row27034Orientation.signs box27034_12_gram0_left 0 0 0 11 (-71475744051561) false = box27034_12_gram1_left := by decide +kernel

def box27034_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_left 0 0 0 11 (-71475744051561) true).map Grid.toRows)
def box27034_12_gram1_right : Option (Grid 12) := box27034_12_gram1_rightRows.map Grid.ofRows
theorem box27034_12_gram1_right_eq : splitChild? row27034Orientation.signs box27034_12_gram0_left 0 0 0 11 (-71475744051561) true = box27034_12_gram1_right := by decide +kernel

theorem box27034_12_gram5_run : box27034_12_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram1_right

def box27034_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram1_right 0 0 4 6 (-117589355706549) false).map Grid.toRows)
def box27034_12_gram5_left : Option (Grid 12) := box27034_12_gram5_leftRows.map Grid.ofRows
theorem box27034_12_gram5_left_eq : splitChild? row27034Orientation.signs box27034_12_gram1_right 0 0 4 6 (-117589355706549) false = box27034_12_gram5_left := by decide +kernel

def box27034_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram1_right 0 0 4 6 (-117589355706549) true).map Grid.toRows)
def box27034_12_gram5_right : Option (Grid 12) := box27034_12_gram5_rightRows.map Grid.ofRows
theorem box27034_12_gram5_right_eq : splitChild? row27034Orientation.signs box27034_12_gram1_right 0 0 4 6 (-117589355706549) true = box27034_12_gram5_right := by decide +kernel

theorem box27034_12_gram144_run : box27034_12_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram0_right

def box27034_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_right 0 0 0 11 (115235118601906) false).map Grid.toRows)
def box27034_12_gram144_left : Option (Grid 12) := box27034_12_gram144_leftRows.map Grid.ofRows
theorem box27034_12_gram144_left_eq : splitChild? row27034Orientation.signs box27034_12_gram0_right 0 0 0 11 (115235118601906) false = box27034_12_gram144_left := by decide +kernel

def box27034_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram0_right 0 0 0 11 (115235118601906) true).map Grid.toRows)
def box27034_12_gram144_right : Option (Grid 12) := box27034_12_gram144_rightRows.map Grid.ofRows
theorem box27034_12_gram144_right_eq : splitChild? row27034Orientation.signs box27034_12_gram0_right 0 0 0 11 (115235118601906) true = box27034_12_gram144_right := by decide +kernel

theorem box27034_12_gram145_run : box27034_12_gram144_left.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram144_left :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram144_left

def box27034_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram144_left 0 0 0 6 (117589355706549) false).map Grid.toRows)
def box27034_12_gram145_left : Option (Grid 12) := box27034_12_gram145_leftRows.map Grid.ofRows
theorem box27034_12_gram145_left_eq : splitChild? row27034Orientation.signs box27034_12_gram144_left 0 0 0 6 (117589355706549) false = box27034_12_gram145_left := by decide +kernel

def box27034_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram144_left 0 0 0 6 (117589355706549) true).map Grid.toRows)
def box27034_12_gram145_right : Option (Grid 12) := box27034_12_gram145_rightRows.map Grid.ofRows
theorem box27034_12_gram145_right_eq : splitChild? row27034Orientation.signs box27034_12_gram144_left 0 0 0 6 (117589355706549) true = box27034_12_gram145_right := by decide +kernel

def box27034_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_12_gram145_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_12_gram237_run0 : Option (Grid 12) := box27034_12_gram237_run0Rows.map Grid.ofRows
theorem box27034_12_gram237_run0_eq : (box27034_12_gram145_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_12_gram237_run0 := by decide +kernel

theorem box27034_12_gram237_run : box27034_12_gram145_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_12_gram237_run0 :=
  box27034_12_gram237_run0_eq

def box27034_12_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram237_run0 0 0 4 6 (-117589355706549) false).map Grid.toRows)
def box27034_12_gram237_left : Option (Grid 12) := box27034_12_gram237_leftRows.map Grid.ofRows
theorem box27034_12_gram237_left_eq : splitChild? row27034Orientation.signs box27034_12_gram237_run0 0 0 4 6 (-117589355706549) false = box27034_12_gram237_left := by decide +kernel

def box27034_12_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram237_run0 0 0 4 6 (-117589355706549) true).map Grid.toRows)
def box27034_12_gram237_right : Option (Grid 12) := box27034_12_gram237_rightRows.map Grid.ofRows
theorem box27034_12_gram237_right_eq : splitChild? row27034Orientation.signs box27034_12_gram237_run0 0 0 4 6 (-117589355706549) true = box27034_12_gram237_right := by decide +kernel

theorem box27034_12_gram386_run : box27034_12_gram144_right.bind (run row27034Orientation.signs 0 0x0) = box27034_12_gram144_right :=
  run_from_zero row27034Orientation.signs 0 box27034_12_gram144_right

def box27034_12_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram144_right 0 0 0 6 (117589355706549) false).map Grid.toRows)
def box27034_12_gram386_left : Option (Grid 12) := box27034_12_gram386_leftRows.map Grid.ofRows
theorem box27034_12_gram386_left_eq : splitChild? row27034Orientation.signs box27034_12_gram144_right 0 0 0 6 (117589355706549) false = box27034_12_gram386_left := by decide +kernel

def box27034_12_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_12_gram144_right 0 0 0 6 (117589355706549) true).map Grid.toRows)
def box27034_12_gram386_right : Option (Grid 12) := box27034_12_gram386_rightRows.map Grid.ofRows
theorem box27034_12_gram386_right_eq : splitChild? row27034Orientation.signs box27034_12_gram144_right 0 0 0 6 (117589355706549) true = box27034_12_gram386_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
