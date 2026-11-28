module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box12134_7_start : Option (Grid 12) := box12134_7_startRows.map Grid.ofRows
theorem box12134_7_start_eq : (some (angleStart row12134Pattern row12134Cuts (206373934487043, 206743370393976))) = box12134_7_start := by decide +kernel

def box12134_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_start.bind (run row12134Orientation.signs 9 0x321021303210213032102130321092b5b765))).map Grid.toRows)
def box12134_7_gram0_run0 : Option (Grid 12) := box12134_7_gram0_run0Rows.map Grid.ofRows
theorem box12134_7_gram0_run0_eq : (box12134_7_start.bind (run row12134Orientation.signs 9 0x321021303210213032102130321092b5b765)) = box12134_7_gram0_run0 := by decide +kernel

theorem box12134_7_gram0_run : box12134_7_start.bind (run row12134Orientation.signs 9 0x321021303210213032102130321092b5b765) = box12134_7_gram0_run0 :=
  box12134_7_gram0_run0_eq

def box12134_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram0_run0 0 0 3 9 (113944985933378) false).map Grid.toRows)
def box12134_7_gram0_left : Option (Grid 12) := box12134_7_gram0_leftRows.map Grid.ofRows
theorem box12134_7_gram0_left_eq : splitChild? row12134Orientation.signs box12134_7_gram0_run0 0 0 3 9 (113944985933378) false = box12134_7_gram0_left := by decide +kernel

def box12134_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram0_run0 0 0 3 9 (113944985933378) true).map Grid.toRows)
def box12134_7_gram0_right : Option (Grid 12) := box12134_7_gram0_rightRows.map Grid.ofRows
theorem box12134_7_gram0_right_eq : splitChild? row12134Orientation.signs box12134_7_gram0_run0 0 0 3 9 (113944985933378) true = box12134_7_gram0_right := by decide +kernel

theorem box12134_7_gram1_run : box12134_7_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram0_left

def box12134_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram0_left 0 0 3 10 (-113944985933378) false).map Grid.toRows)
def box12134_7_gram1_left : Option (Grid 12) := box12134_7_gram1_leftRows.map Grid.ofRows
theorem box12134_7_gram1_left_eq : splitChild? row12134Orientation.signs box12134_7_gram0_left 0 0 3 10 (-113944985933378) false = box12134_7_gram1_left := by decide +kernel

def box12134_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram0_left 0 0 3 10 (-113944985933378) true).map Grid.toRows)
def box12134_7_gram1_right : Option (Grid 12) := box12134_7_gram1_rightRows.map Grid.ofRows
theorem box12134_7_gram1_right_eq : splitChild? row12134Orientation.signs box12134_7_gram0_left 0 0 3 10 (-113944985933378) true = box12134_7_gram1_right := by decide +kernel

theorem box12134_7_gram43_run : box12134_7_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram1_right

def box12134_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram1_right 0 0 9 10 (113944985933378) false).map Grid.toRows)
def box12134_7_gram43_left : Option (Grid 12) := box12134_7_gram43_leftRows.map Grid.ofRows
theorem box12134_7_gram43_left_eq : splitChild? row12134Orientation.signs box12134_7_gram1_right 0 0 9 10 (113944985933378) false = box12134_7_gram43_left := by decide +kernel

def box12134_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram1_right 0 0 9 10 (113944985933378) true).map Grid.toRows)
def box12134_7_gram43_right : Option (Grid 12) := box12134_7_gram43_rightRows.map Grid.ofRows
theorem box12134_7_gram43_right_eq : splitChild? row12134Orientation.signs box12134_7_gram1_right 0 0 9 10 (113944985933378) true = box12134_7_gram43_right := by decide +kernel

def box12134_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram0_right.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
def box12134_7_gram106_run0 : Option (Grid 12) := box12134_7_gram106_run0Rows.map Grid.ofRows
theorem box12134_7_gram106_run0_eq : (box12134_7_gram0_right.bind (run row12134Orientation.signs 1 0x5398)) = box12134_7_gram106_run0 := by decide +kernel

theorem box12134_7_gram106_run : box12134_7_gram0_right.bind (run row12134Orientation.signs 1 0x5398) = box12134_7_gram106_run0 :=
  box12134_7_gram106_run0_eq

def box12134_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram106_run0 0 0 3 10 (-113944985933378) false).map Grid.toRows)
def box12134_7_gram106_left : Option (Grid 12) := box12134_7_gram106_leftRows.map Grid.ofRows
theorem box12134_7_gram106_left_eq : splitChild? row12134Orientation.signs box12134_7_gram106_run0 0 0 3 10 (-113944985933378) false = box12134_7_gram106_left := by decide +kernel

def box12134_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram106_run0 0 0 3 10 (-113944985933378) true).map Grid.toRows)
def box12134_7_gram106_right : Option (Grid 12) := box12134_7_gram106_rightRows.map Grid.ofRows
theorem box12134_7_gram106_right_eq : splitChild? row12134Orientation.signs box12134_7_gram106_run0 0 0 3 10 (-113944985933378) true = box12134_7_gram106_right := by decide +kernel

theorem box12134_7_gram138_run : box12134_7_gram106_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram106_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram106_right

def box12134_7_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram106_right 0 0 9 10 (113944985933378) false).map Grid.toRows)
def box12134_7_gram138_left : Option (Grid 12) := box12134_7_gram138_leftRows.map Grid.ofRows
theorem box12134_7_gram138_left_eq : splitChild? row12134Orientation.signs box12134_7_gram106_right 0 0 9 10 (113944985933378) false = box12134_7_gram138_left := by decide +kernel

def box12134_7_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram106_right 0 0 9 10 (113944985933378) true).map Grid.toRows)
def box12134_7_gram138_right : Option (Grid 12) := box12134_7_gram138_rightRows.map Grid.ofRows
theorem box12134_7_gram138_right_eq : splitChild? row12134Orientation.signs box12134_7_gram106_right 0 0 9 10 (113944985933378) true = box12134_7_gram138_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
