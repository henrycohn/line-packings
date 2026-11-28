module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box20987_8_start : Option (Grid 12) := box20987_8_startRows.map Grid.ofRows
theorem box20987_8_start_eq : (some (angleStart row20987Pattern row20987Cuts (206743370393976, 207112806300908))) = box20987_8_start := by decide +kernel

def box20987_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_start.bind (run row20987Orientation.signs 7 0x21305471b475b273853163406310))).map Grid.toRows)
def box20987_8_gram0_run0 : Option (Grid 12) := box20987_8_gram0_run0Rows.map Grid.ofRows
theorem box20987_8_gram0_run0_eq : (box20987_8_start.bind (run row20987Orientation.signs 7 0x21305471b475b273853163406310)) = box20987_8_gram0_run0 := by decide +kernel

theorem box20987_8_gram0_run : box20987_8_start.bind (run row20987Orientation.signs 7 0x21305471b475b273853163406310) = box20987_8_gram0_run0 :=
  box20987_8_gram0_run0_eq

def box20987_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram0_run0 0 0 0 11 (63989605119047) false).map Grid.toRows)
def box20987_8_gram0_left : Option (Grid 12) := box20987_8_gram0_leftRows.map Grid.ofRows
theorem box20987_8_gram0_left_eq : splitChild? row20987Orientation.signs box20987_8_gram0_run0 0 0 0 11 (63989605119047) false = box20987_8_gram0_left := by decide +kernel

def box20987_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram0_run0 0 0 0 11 (63989605119047) true).map Grid.toRows)
def box20987_8_gram0_right : Option (Grid 12) := box20987_8_gram0_rightRows.map Grid.ofRows
theorem box20987_8_gram0_right_eq : splitChild? row20987Orientation.signs box20987_8_gram0_run0 0 0 0 11 (63989605119047) true = box20987_8_gram0_right := by decide +kernel

def box20987_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram0_right.bind (run row20987Orientation.signs 6 0x654370325021213032102153))).map Grid.toRows)
def box20987_8_gram16_run0 : Option (Grid 12) := box20987_8_gram16_run0Rows.map Grid.ofRows
theorem box20987_8_gram16_run0_eq : (box20987_8_gram0_right.bind (run row20987Orientation.signs 6 0x654370325021213032102153)) = box20987_8_gram16_run0 := by decide +kernel

theorem box20987_8_gram16_run : box20987_8_gram0_right.bind (run row20987Orientation.signs 6 0x654370325021213032102153) = box20987_8_gram16_run0 :=
  box20987_8_gram16_run0_eq

def box20987_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_run0 0 0 0 11 (135551205709977) false).map Grid.toRows)
def box20987_8_gram16_left : Option (Grid 12) := box20987_8_gram16_leftRows.map Grid.ofRows
theorem box20987_8_gram16_left_eq : splitChild? row20987Orientation.signs box20987_8_gram16_run0 0 0 0 11 (135551205709977) false = box20987_8_gram16_left := by decide +kernel

def box20987_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_run0 0 0 0 11 (135551205709977) true).map Grid.toRows)
def box20987_8_gram16_right : Option (Grid 12) := box20987_8_gram16_rightRows.map Grid.ofRows
theorem box20987_8_gram16_right_eq : splitChild? row20987Orientation.signs box20987_8_gram16_run0 0 0 0 11 (135551205709977) true = box20987_8_gram16_right := by decide +kernel

theorem box20987_8_gram38_run : box20987_8_gram16_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram16_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram16_right

def box20987_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_right 0 0 0 7 (78893965651621) false).map Grid.toRows)
def box20987_8_gram38_left : Option (Grid 12) := box20987_8_gram38_leftRows.map Grid.ofRows
theorem box20987_8_gram38_left_eq : splitChild? row20987Orientation.signs box20987_8_gram16_right 0 0 0 7 (78893965651621) false = box20987_8_gram38_left := by decide +kernel

def box20987_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_right 0 0 0 7 (78893965651621) true).map Grid.toRows)
def box20987_8_gram38_right : Option (Grid 12) := box20987_8_gram38_rightRows.map Grid.ofRows
theorem box20987_8_gram38_right_eq : splitChild? row20987Orientation.signs box20987_8_gram16_right 0 0 0 7 (78893965651621) true = box20987_8_gram38_right := by decide +kernel

def box20987_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640))).map Grid.toRows)
def box20987_8_gram40_run0 : Option (Grid 12) := box20987_8_gram40_run0Rows.map Grid.ofRows
theorem box20987_8_gram40_run0_eq : (box20987_8_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640)) = box20987_8_gram40_run0 := by decide +kernel

theorem box20987_8_gram40_run : box20987_8_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640) = box20987_8_gram40_run0 :=
  box20987_8_gram40_run0_eq

def box20987_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram40_run0 0 0 0 11 (171332006005442) false).map Grid.toRows)
def box20987_8_gram40_left : Option (Grid 12) := box20987_8_gram40_leftRows.map Grid.ofRows
theorem box20987_8_gram40_left_eq : splitChild? row20987Orientation.signs box20987_8_gram40_run0 0 0 0 11 (171332006005442) false = box20987_8_gram40_left := by decide +kernel

def box20987_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram40_run0 0 0 0 11 (171332006005442) true).map Grid.toRows)
def box20987_8_gram40_right : Option (Grid 12) := box20987_8_gram40_rightRows.map Grid.ofRows
theorem box20987_8_gram40_right_eq : splitChild? row20987Orientation.signs box20987_8_gram40_run0 0 0 0 11 (171332006005442) true = box20987_8_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
