module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27970_7_start : Option (Grid 12) := box27970_7_startRows.map Grid.ofRows
theorem box27970_7_start_eq : (some (angleStart row27970Pattern row27970Cuts (206373934487043, 206743370393976))) = box27970_7_start := by decide +kernel

def box27970_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130a093b286a3958271))).map Grid.toRows)
def box27970_7_gram0_run0 : Option (Grid 12) := box27970_7_gram0_run0Rows.map Grid.ofRows
theorem box27970_7_gram0_run0_eq : (box27970_7_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130a093b286a3958271)) = box27970_7_gram0_run0 := by decide +kernel

theorem box27970_7_gram0_run : box27970_7_start.bind (run row27970Orientation.signs 12 0x32102130321021303210213032102130a093b286a3958271) = box27970_7_gram0_run0 :=
  box27970_7_gram0_run0_eq

def box27970_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram0_run0 0 0 3 11 (-113944985933378) false).map Grid.toRows)
def box27970_7_gram0_left : Option (Grid 12) := box27970_7_gram0_leftRows.map Grid.ofRows
theorem box27970_7_gram0_left_eq : splitChild? row27970Orientation.signs box27970_7_gram0_run0 0 0 3 11 (-113944985933378) false = box27970_7_gram0_left := by decide +kernel

def box27970_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram0_run0 0 0 3 11 (-113944985933378) true).map Grid.toRows)
def box27970_7_gram0_right : Option (Grid 12) := box27970_7_gram0_rightRows.map Grid.ofRows
theorem box27970_7_gram0_right_eq : splitChild? row27970Orientation.signs box27970_7_gram0_run0 0 0 3 11 (-113944985933378) true = box27970_7_gram0_right := by decide +kernel

theorem box27970_7_gram1_run : box27970_7_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram0_left

def box27970_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram0_left 0 0 1 11 (81430220119842) false).map Grid.toRows)
def box27970_7_gram1_left : Option (Grid 12) := box27970_7_gram1_leftRows.map Grid.ofRows
theorem box27970_7_gram1_left_eq : splitChild? row27970Orientation.signs box27970_7_gram0_left 0 0 1 11 (81430220119842) false = box27970_7_gram1_left := by decide +kernel

def box27970_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram0_left 0 0 1 11 (81430220119842) true).map Grid.toRows)
def box27970_7_gram1_right : Option (Grid 12) := box27970_7_gram1_rightRows.map Grid.ofRows
theorem box27970_7_gram1_right_eq : splitChild? row27970Orientation.signs box27970_7_gram0_left 0 0 1 11 (81430220119842) true = box27970_7_gram1_right := by decide +kernel

theorem box27970_7_gram2_run : box27970_7_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram1_left

def box27970_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram1_left 0 0 3 11 (-160344178163677) false).map Grid.toRows)
def box27970_7_gram2_left : Option (Grid 12) := box27970_7_gram2_leftRows.map Grid.ofRows
theorem box27970_7_gram2_left_eq : splitChild? row27970Orientation.signs box27970_7_gram1_left 0 0 3 11 (-160344178163677) false = box27970_7_gram2_left := by decide +kernel

def box27970_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram1_left 0 0 3 11 (-160344178163677) true).map Grid.toRows)
def box27970_7_gram2_right : Option (Grid 12) := box27970_7_gram2_rightRows.map Grid.ofRows
theorem box27970_7_gram2_right_eq : splitChild? row27970Orientation.signs box27970_7_gram1_left 0 0 3 11 (-160344178163677) true = box27970_7_gram2_right := by decide +kernel

theorem box27970_7_gram12_run : box27970_7_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram2_right

def box27970_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram2_right 0 0 1 11 (51288410796311) false).map Grid.toRows)
def box27970_7_gram12_left : Option (Grid 12) := box27970_7_gram12_leftRows.map Grid.ofRows
theorem box27970_7_gram12_left_eq : splitChild? row27970Orientation.signs box27970_7_gram2_right 0 0 1 11 (51288410796311) false = box27970_7_gram12_left := by decide +kernel

def box27970_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram2_right 0 0 1 11 (51288410796311) true).map Grid.toRows)
def box27970_7_gram12_right : Option (Grid 12) := box27970_7_gram12_rightRows.map Grid.ofRows
theorem box27970_7_gram12_right_eq : splitChild? row27970Orientation.signs box27970_7_gram2_right 0 0 1 11 (51288410796311) true = box27970_7_gram12_right := by decide +kernel

def box27970_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram0_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
def box27970_7_gram50_run0 : Option (Grid 12) := box27970_7_gram50_run0Rows.map Grid.ofRows
theorem box27970_7_gram50_run0_eq : (box27970_7_gram0_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_7_gram50_run0 := by decide +kernel

theorem box27970_7_gram50_run : box27970_7_gram0_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_7_gram50_run0 :=
  box27970_7_gram50_run0_eq

def box27970_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram50_run0 0 0 1 11 (113188284582429) false).map Grid.toRows)
def box27970_7_gram50_left : Option (Grid 12) := box27970_7_gram50_leftRows.map Grid.ofRows
theorem box27970_7_gram50_left_eq : splitChild? row27970Orientation.signs box27970_7_gram50_run0 0 0 1 11 (113188284582429) false = box27970_7_gram50_left := by decide +kernel

def box27970_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram50_run0 0 0 1 11 (113188284582429) true).map Grid.toRows)
def box27970_7_gram50_right : Option (Grid 12) := box27970_7_gram50_rightRows.map Grid.ofRows
theorem box27970_7_gram50_right_eq : splitChild? row27970Orientation.signs box27970_7_gram50_run0 0 0 1 11 (113188284582429) true = box27970_7_gram50_right := by decide +kernel

theorem box27970_7_gram51_run : box27970_7_gram50_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram50_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram50_left

def box27970_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram50_left 0 0 3 11 (-67545793703079) false).map Grid.toRows)
def box27970_7_gram51_left : Option (Grid 12) := box27970_7_gram51_leftRows.map Grid.ofRows
theorem box27970_7_gram51_left_eq : splitChild? row27970Orientation.signs box27970_7_gram50_left 0 0 3 11 (-67545793703079) false = box27970_7_gram51_left := by decide +kernel

def box27970_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram50_left 0 0 3 11 (-67545793703079) true).map Grid.toRows)
def box27970_7_gram51_right : Option (Grid 12) := box27970_7_gram51_rightRows.map Grid.ofRows
theorem box27970_7_gram51_right_eq : splitChild? row27970Orientation.signs box27970_7_gram50_left 0 0 3 11 (-67545793703079) true = box27970_7_gram51_right := by decide +kernel

theorem box27970_7_gram52_run : box27970_7_gram51_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram51_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram51_left

def box27970_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram51_left 0 0 1 11 (67167443027604) false).map Grid.toRows)
def box27970_7_gram52_left : Option (Grid 12) := box27970_7_gram52_leftRows.map Grid.ofRows
theorem box27970_7_gram52_left_eq : splitChild? row27970Orientation.signs box27970_7_gram51_left 0 0 1 11 (67167443027604) false = box27970_7_gram52_left := by decide +kernel

def box27970_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram51_left 0 0 1 11 (67167443027604) true).map Grid.toRows)
def box27970_7_gram52_right : Option (Grid 12) := box27970_7_gram52_rightRows.map Grid.ofRows
theorem box27970_7_gram52_right_eq : splitChild? row27970Orientation.signs box27970_7_gram51_left 0 0 1 11 (67167443027604) true = box27970_7_gram52_right := by decide +kernel

theorem box27970_7_gram68_run : box27970_7_gram52_right.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram52_right :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram52_right

def box27970_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram52_right 0 0 3 11 (-90745389818229) false).map Grid.toRows)
def box27970_7_gram68_left : Option (Grid 12) := box27970_7_gram68_leftRows.map Grid.ofRows
theorem box27970_7_gram68_left_eq : splitChild? row27970Orientation.signs box27970_7_gram52_right 0 0 3 11 (-90745389818229) false = box27970_7_gram68_left := by decide +kernel

def box27970_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram52_right 0 0 3 11 (-90745389818229) true).map Grid.toRows)
def box27970_7_gram68_right : Option (Grid 12) := box27970_7_gram68_rightRows.map Grid.ofRows
theorem box27970_7_gram68_right_eq : splitChild? row27970Orientation.signs box27970_7_gram52_right 0 0 3 11 (-90745389818229) true = box27970_7_gram68_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
