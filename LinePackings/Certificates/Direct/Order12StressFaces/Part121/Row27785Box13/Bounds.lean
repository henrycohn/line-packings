module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27785_13_start : Option (Grid 12) := box27785_13_startRows.map Grid.ofRows
theorem box27785_13_start_eq : (some (angleStart row27785Pattern row27785Cuts (208590549928640, 208959985835573))) = box27785_13_start := by decide +kernel

def box27785_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_start.bind (run row27785Orientation.signs 15 0x32102130321076b221303210b27676b221308430321042b7b27682714390))).map Grid.toRows)
def box27785_13_gram0_run0 : Option (Grid 12) := box27785_13_gram0_run0Rows.map Grid.ofRows
theorem box27785_13_gram0_run0_eq : (box27785_13_start.bind (run row27785Orientation.signs 15 0x32102130321076b221303210b27676b221308430321042b7b27682714390)) = box27785_13_gram0_run0 := by decide +kernel

theorem box27785_13_gram0_run : box27785_13_start.bind (run row27785Orientation.signs 15 0x32102130321076b221303210b27676b221308430321042b7b27682714390) = box27785_13_gram0_run0 :=
  box27785_13_gram0_run0_eq

def box27785_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram0_run0 0 0 4 8 (-109168321900154) false).map Grid.toRows)
def box27785_13_gram0_left : Option (Grid 12) := box27785_13_gram0_leftRows.map Grid.ofRows
theorem box27785_13_gram0_left_eq : splitChild? row27785Orientation.signs box27785_13_gram0_run0 0 0 4 8 (-109168321900154) false = box27785_13_gram0_left := by decide +kernel

def box27785_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram0_run0 0 0 4 8 (-109168321900154) true).map Grid.toRows)
def box27785_13_gram0_right : Option (Grid 12) := box27785_13_gram0_rightRows.map Grid.ofRows
theorem box27785_13_gram0_right_eq : splitChild? row27785Orientation.signs box27785_13_gram0_run0 0 0 4 8 (-109168321900154) true = box27785_13_gram0_right := by decide +kernel

theorem box27785_13_gram10_run : box27785_13_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_13_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_13_gram0_right

def box27785_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram0_right 0 0 3 4 (125274679540669) false).map Grid.toRows)
def box27785_13_gram10_left : Option (Grid 12) := box27785_13_gram10_leftRows.map Grid.ofRows
theorem box27785_13_gram10_left_eq : splitChild? row27785Orientation.signs box27785_13_gram0_right 0 0 3 4 (125274679540669) false = box27785_13_gram10_left := by decide +kernel

def box27785_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram0_right 0 0 3 4 (125274679540669) true).map Grid.toRows)
def box27785_13_gram10_right : Option (Grid 12) := box27785_13_gram10_rightRows.map Grid.ofRows
theorem box27785_13_gram10_right_eq : splitChild? row27785Orientation.signs box27785_13_gram0_right 0 0 3 4 (125274679540669) true = box27785_13_gram10_right := by decide +kernel

theorem box27785_13_gram11_run : box27785_13_gram10_left.bind (run row27785Orientation.signs 0 0x0) = box27785_13_gram10_left :=
  run_from_zero row27785Orientation.signs 0 box27785_13_gram10_left

def box27785_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram10_left 0 0 4 8 (-68425307001241) false).map Grid.toRows)
def box27785_13_gram11_left : Option (Grid 12) := box27785_13_gram11_leftRows.map Grid.ofRows
theorem box27785_13_gram11_left_eq : splitChild? row27785Orientation.signs box27785_13_gram10_left 0 0 4 8 (-68425307001241) false = box27785_13_gram11_left := by decide +kernel

def box27785_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram10_left 0 0 4 8 (-68425307001241) true).map Grid.toRows)
def box27785_13_gram11_right : Option (Grid 12) := box27785_13_gram11_rightRows.map Grid.ofRows
theorem box27785_13_gram11_right_eq : splitChild? row27785Orientation.signs box27785_13_gram10_left 0 0 4 8 (-68425307001241) true = box27785_13_gram11_right := by decide +kernel

theorem box27785_13_gram12_run : box27785_13_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_13_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_13_gram11_left

def box27785_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram11_left 0 0 3 4 (87945217853119) false).map Grid.toRows)
def box27785_13_gram12_left : Option (Grid 12) := box27785_13_gram12_leftRows.map Grid.ofRows
theorem box27785_13_gram12_left_eq : splitChild? row27785Orientation.signs box27785_13_gram11_left 0 0 3 4 (87945217853119) false = box27785_13_gram12_left := by decide +kernel

def box27785_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram11_left 0 0 3 4 (87945217853119) true).map Grid.toRows)
def box27785_13_gram12_right : Option (Grid 12) := box27785_13_gram12_rightRows.map Grid.ofRows
theorem box27785_13_gram12_right_eq : splitChild? row27785Orientation.signs box27785_13_gram11_left 0 0 3 4 (87945217853119) true = box27785_13_gram12_right := by decide +kernel

def box27785_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384))).map Grid.toRows)
def box27785_13_gram26_run0 : Option (Grid 12) := box27785_13_gram26_run0Rows.map Grid.ofRows
theorem box27785_13_gram26_run0_eq : (box27785_13_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384)) = box27785_13_gram26_run0 := by decide +kernel

theorem box27785_13_gram26_run : box27785_13_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384) = box27785_13_gram26_run0 :=
  box27785_13_gram26_run0_eq

def box27785_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram26_run0 0 0 4 8 (-88796814450698) false).map Grid.toRows)
def box27785_13_gram26_left : Option (Grid 12) := box27785_13_gram26_leftRows.map Grid.ofRows
theorem box27785_13_gram26_left_eq : splitChild? row27785Orientation.signs box27785_13_gram26_run0 0 0 4 8 (-88796814450698) false = box27785_13_gram26_left := by decide +kernel

def box27785_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram26_run0 0 0 4 8 (-88796814450698) true).map Grid.toRows)
def box27785_13_gram26_right : Option (Grid 12) := box27785_13_gram26_rightRows.map Grid.ofRows
theorem box27785_13_gram26_right_eq : splitChild? row27785Orientation.signs box27785_13_gram26_run0 0 0 4 8 (-88796814450698) true = box27785_13_gram26_right := by decide +kernel

def box27785_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram26_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
def box27785_13_gram42_run0 : Option (Grid 12) := box27785_13_gram42_run0Rows.map Grid.ofRows
theorem box27785_13_gram42_run0_eq : (box27785_13_gram26_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_13_gram42_run0 := by decide +kernel

theorem box27785_13_gram42_run : box27785_13_gram26_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_13_gram42_run0 :=
  box27785_13_gram42_run0_eq

def box27785_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram42_run0 0 0 3 4 (106609948696894) false).map Grid.toRows)
def box27785_13_gram42_left : Option (Grid 12) := box27785_13_gram42_leftRows.map Grid.ofRows
theorem box27785_13_gram42_left_eq : splitChild? row27785Orientation.signs box27785_13_gram42_run0 0 0 3 4 (106609948696894) false = box27785_13_gram42_left := by decide +kernel

def box27785_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram42_run0 0 0 3 4 (106609948696894) true).map Grid.toRows)
def box27785_13_gram42_right : Option (Grid 12) := box27785_13_gram42_rightRows.map Grid.ofRows
theorem box27785_13_gram42_right_eq : splitChild? row27785Orientation.signs box27785_13_gram42_run0 0 0 3 4 (106609948696894) true = box27785_13_gram42_right := by decide +kernel

def box27785_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_13_gram42_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031))).map Grid.toRows)
def box27785_13_gram52_run0 : Option (Grid 12) := box27785_13_gram52_run0Rows.map Grid.ofRows
theorem box27785_13_gram52_run0_eq : (box27785_13_gram42_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031)) = box27785_13_gram52_run0 := by decide +kernel

theorem box27785_13_gram52_run : box27785_13_gram42_right.bind (run row27785Orientation.signs 8 0xa19797b454a3b4939143a04390434031) = box27785_13_gram52_run0 :=
  box27785_13_gram52_run0_eq

def box27785_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram52_run0 0 0 4 8 (-78611060725970) false).map Grid.toRows)
def box27785_13_gram52_left : Option (Grid 12) := box27785_13_gram52_leftRows.map Grid.ofRows
theorem box27785_13_gram52_left_eq : splitChild? row27785Orientation.signs box27785_13_gram52_run0 0 0 4 8 (-78611060725970) false = box27785_13_gram52_left := by decide +kernel

def box27785_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_13_gram52_run0 0 0 4 8 (-78611060725970) true).map Grid.toRows)
def box27785_13_gram52_right : Option (Grid 12) := box27785_13_gram52_rightRows.map Grid.ofRows
theorem box27785_13_gram52_right_eq : splitChild? row27785Orientation.signs box27785_13_gram52_run0 0 0 4 8 (-78611060725970) true = box27785_13_gram52_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
