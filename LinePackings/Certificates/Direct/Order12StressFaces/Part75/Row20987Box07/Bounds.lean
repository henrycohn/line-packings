module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box20987_7_start : Option (Grid 12) := box20987_7_startRows.map Grid.ofRows
theorem box20987_7_start_eq : (some (angleStart row20987Pattern row20987Cuts (206373934487043, 206743370393976))) = box20987_7_start := by decide +kernel

def box20987_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_start.bind (run row20987Orientation.signs 9 0x2153547121303210b475b273853163406310))).map Grid.toRows)
def box20987_7_gram0_run0 : Option (Grid 12) := box20987_7_gram0_run0Rows.map Grid.ofRows
theorem box20987_7_gram0_run0_eq : (box20987_7_start.bind (run row20987Orientation.signs 9 0x2153547121303210b475b273853163406310)) = box20987_7_gram0_run0 := by decide +kernel

theorem box20987_7_gram0_run : box20987_7_start.bind (run row20987Orientation.signs 9 0x2153547121303210b475b273853163406310) = box20987_7_gram0_run0 :=
  box20987_7_gram0_run0_eq

def box20987_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram0_run0 0 0 0 11 (61995697948110) false).map Grid.toRows)
def box20987_7_gram0_left : Option (Grid 12) := box20987_7_gram0_leftRows.map Grid.ofRows
theorem box20987_7_gram0_left_eq : splitChild? row20987Orientation.signs box20987_7_gram0_run0 0 0 0 11 (61995697948110) false = box20987_7_gram0_left := by decide +kernel

def box20987_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram0_run0 0 0 0 11 (61995697948110) true).map Grid.toRows)
def box20987_7_gram0_right : Option (Grid 12) := box20987_7_gram0_rightRows.map Grid.ofRows
theorem box20987_7_gram0_right_eq : splitChild? row20987Orientation.signs box20987_7_gram0_run0 0 0 0 11 (61995697948110) true = box20987_7_gram0_right := by decide +kernel

def box20987_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram0_right.bind (run row20987Orientation.signs 13 0x7032321021535021213032102153654321303210215321303210))).map Grid.toRows)
def box20987_7_gram16_run0 : Option (Grid 12) := box20987_7_gram16_run0Rows.map Grid.ofRows
theorem box20987_7_gram16_run0_eq : (box20987_7_gram0_right.bind (run row20987Orientation.signs 13 0x7032321021535021213032102153654321303210215321303210)) = box20987_7_gram16_run0 := by decide +kernel

theorem box20987_7_gram16_run : box20987_7_gram0_right.bind (run row20987Orientation.signs 13 0x7032321021535021213032102153654321303210215321303210) = box20987_7_gram16_run0 :=
  box20987_7_gram16_run0_eq

def box20987_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram16_run0 0 0 0 11 (134369534171043) false).map Grid.toRows)
def box20987_7_gram16_left : Option (Grid 12) := box20987_7_gram16_leftRows.map Grid.ofRows
theorem box20987_7_gram16_left_eq : splitChild? row20987Orientation.signs box20987_7_gram16_run0 0 0 0 11 (134369534171043) false = box20987_7_gram16_left := by decide +kernel

def box20987_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram16_run0 0 0 0 11 (134369534171043) true).map Grid.toRows)
def box20987_7_gram16_right : Option (Grid 12) := box20987_7_gram16_rightRows.map Grid.ofRows
theorem box20987_7_gram16_right_eq : splitChild? row20987Orientation.signs box20987_7_gram16_run0 0 0 0 11 (134369534171043) true = box20987_7_gram16_right := by decide +kernel

def box20987_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram16_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
def box20987_7_gram38_run0 : Option (Grid 12) := box20987_7_gram38_run0Rows.map Grid.ofRows
theorem box20987_7_gram38_run0_eq : (box20987_7_gram16_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_7_gram38_run0 := by decide +kernel

theorem box20987_7_gram38_run : box20987_7_gram16_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_7_gram38_run0 :=
  box20987_7_gram38_run0_eq

def box20987_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram38_run0 0 0 0 7 (78598446219457) false).map Grid.toRows)
def box20987_7_gram38_left : Option (Grid 12) := box20987_7_gram38_leftRows.map Grid.ofRows
theorem box20987_7_gram38_left_eq : splitChild? row20987Orientation.signs box20987_7_gram38_run0 0 0 0 7 (78598446219457) false = box20987_7_gram38_left := by decide +kernel

def box20987_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram38_run0 0 0 0 7 (78598446219457) true).map Grid.toRows)
def box20987_7_gram38_right : Option (Grid 12) := box20987_7_gram38_rightRows.map Grid.ofRows
theorem box20987_7_gram38_right_eq : splitChild? row20987Orientation.signs box20987_7_gram38_run0 0 0 0 7 (78598446219457) true = box20987_7_gram38_right := by decide +kernel

def box20987_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640))).map Grid.toRows)
def box20987_7_gram40_run0 : Option (Grid 12) := box20987_7_gram40_run0Rows.map Grid.ofRows
theorem box20987_7_gram40_run0_eq : (box20987_7_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640)) = box20987_7_gram40_run0 := by decide +kernel

theorem box20987_7_gram40_run : box20987_7_gram38_right.bind (run row20987Orientation.signs 2 0xb3757640) = box20987_7_gram40_run0 :=
  box20987_7_gram40_run0_eq

def box20987_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram40_run0 0 0 0 11 (170556452282509) false).map Grid.toRows)
def box20987_7_gram40_left : Option (Grid 12) := box20987_7_gram40_leftRows.map Grid.ofRows
theorem box20987_7_gram40_left_eq : splitChild? row20987Orientation.signs box20987_7_gram40_run0 0 0 0 11 (170556452282509) false = box20987_7_gram40_left := by decide +kernel

def box20987_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram40_run0 0 0 0 11 (170556452282509) true).map Grid.toRows)
def box20987_7_gram40_right : Option (Grid 12) := box20987_7_gram40_rightRows.map Grid.ofRows
theorem box20987_7_gram40_right_eq : splitChild? row20987Orientation.signs box20987_7_gram40_run0 0 0 0 11 (170556452282509) true = box20987_7_gram40_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
