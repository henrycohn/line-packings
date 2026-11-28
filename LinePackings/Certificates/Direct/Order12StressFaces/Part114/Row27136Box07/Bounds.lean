module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27136_7_start : Option (Grid 12) := box27136_7_startRows.map Grid.ofRows
theorem box27136_7_start_eq : (some (angleStart row27136Pattern row27136Cuts (206373934487043, 206743370393976))) = box27136_7_start := by decide +kernel

def box27136_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_start.bind (run row27136Orientation.signs 12 0x32109276769221303210927654a3ba53a043769290412130))).map Grid.toRows)
def box27136_7_gram0_run0 : Option (Grid 12) := box27136_7_gram0_run0Rows.map Grid.ofRows
theorem box27136_7_gram0_run0_eq : (box27136_7_start.bind (run row27136Orientation.signs 12 0x32109276769221303210927654a3ba53a043769290412130)) = box27136_7_gram0_run0 := by decide +kernel

theorem box27136_7_gram0_run : box27136_7_start.bind (run row27136Orientation.signs 12 0x32109276769221303210927654a3ba53a043769290412130) = box27136_7_gram0_run0 :=
  box27136_7_gram0_run0_eq

def box27136_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram0_run0 0 0 4 7 (-112544477981022) false).map Grid.toRows)
def box27136_7_gram0_left : Option (Grid 12) := box27136_7_gram0_leftRows.map Grid.ofRows
theorem box27136_7_gram0_left_eq : splitChild? row27136Orientation.signs box27136_7_gram0_run0 0 0 4 7 (-112544477981022) false = box27136_7_gram0_left := by decide +kernel

def box27136_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram0_run0 0 0 4 7 (-112544477981022) true).map Grid.toRows)
def box27136_7_gram0_right : Option (Grid 12) := box27136_7_gram0_rightRows.map Grid.ofRows
theorem box27136_7_gram0_right_eq : splitChild? row27136Orientation.signs box27136_7_gram0_run0 0 0 4 7 (-112544477981022) true = box27136_7_gram0_right := by decide +kernel

def box27136_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram0_right.bind (run row27136Orientation.signs 1 0xa974))).map Grid.toRows)
def box27136_7_gram2_run0 : Option (Grid 12) := box27136_7_gram2_run0Rows.map Grid.ofRows
theorem box27136_7_gram2_run0_eq : (box27136_7_gram0_right.bind (run row27136Orientation.signs 1 0xa974)) = box27136_7_gram2_run0 := by decide +kernel

theorem box27136_7_gram2_run : box27136_7_gram0_right.bind (run row27136Orientation.signs 1 0xa974) = box27136_7_gram2_run0 :=
  box27136_7_gram2_run0_eq

def box27136_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram2_run0 0 0 3 7 (116139792878994) false).map Grid.toRows)
def box27136_7_gram2_left : Option (Grid 12) := box27136_7_gram2_leftRows.map Grid.ofRows
theorem box27136_7_gram2_left_eq : splitChild? row27136Orientation.signs box27136_7_gram2_run0 0 0 3 7 (116139792878994) false = box27136_7_gram2_left := by decide +kernel

def box27136_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram2_run0 0 0 3 7 (116139792878994) true).map Grid.toRows)
def box27136_7_gram2_right : Option (Grid 12) := box27136_7_gram2_rightRows.map Grid.ofRows
theorem box27136_7_gram2_right_eq : splitChild? row27136Orientation.signs box27136_7_gram2_run0 0 0 3 7 (116139792878994) true = box27136_7_gram2_right := by decide +kernel

def box27136_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_7_gram2_right.bind (run row27136Orientation.signs 3 0xb051b198b9a3))).map Grid.toRows)
def box27136_7_gram18_run0 : Option (Grid 12) := box27136_7_gram18_run0Rows.map Grid.ofRows
theorem box27136_7_gram18_run0_eq : (box27136_7_gram2_right.bind (run row27136Orientation.signs 3 0xb051b198b9a3)) = box27136_7_gram18_run0 := by decide +kernel

theorem box27136_7_gram18_run : box27136_7_gram2_right.bind (run row27136Orientation.signs 3 0xb051b198b9a3) = box27136_7_gram18_run0 :=
  box27136_7_gram18_run0_eq

def box27136_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram18_run0 0 0 4 7 (-66845539726901) false).map Grid.toRows)
def box27136_7_gram18_left : Option (Grid 12) := box27136_7_gram18_leftRows.map Grid.ofRows
theorem box27136_7_gram18_left_eq : splitChild? row27136Orientation.signs box27136_7_gram18_run0 0 0 4 7 (-66845539726901) false = box27136_7_gram18_left := by decide +kernel

def box27136_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram18_run0 0 0 4 7 (-66845539726901) true).map Grid.toRows)
def box27136_7_gram18_right : Option (Grid 12) := box27136_7_gram18_rightRows.map Grid.ofRows
theorem box27136_7_gram18_right_eq : splitChild? row27136Orientation.signs box27136_7_gram18_run0 0 0 4 7 (-66845539726901) true = box27136_7_gram18_right := by decide +kernel

theorem box27136_7_gram28_run : box27136_7_gram18_right.bind (run row27136Orientation.signs 0 0x0) = box27136_7_gram18_right :=
  run_from_zero row27136Orientation.signs 0 box27136_7_gram18_right

def box27136_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram18_right 0 0 3 7 (161441581636485) false).map Grid.toRows)
def box27136_7_gram28_left : Option (Grid 12) := box27136_7_gram28_leftRows.map Grid.ofRows
theorem box27136_7_gram28_left_eq : splitChild? row27136Orientation.signs box27136_7_gram18_right 0 0 3 7 (161441581636485) false = box27136_7_gram28_left := by decide +kernel

def box27136_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram18_right 0 0 3 7 (161441581636485) true).map Grid.toRows)
def box27136_7_gram28_right : Option (Grid 12) := box27136_7_gram28_rightRows.map Grid.ofRows
theorem box27136_7_gram28_right_eq : splitChild? row27136Orientation.signs box27136_7_gram18_right 0 0 3 7 (161441581636485) true = box27136_7_gram28_right := by decide +kernel

theorem box27136_7_gram29_run : box27136_7_gram28_left.bind (run row27136Orientation.signs 0 0x0) = box27136_7_gram28_left :=
  run_from_zero row27136Orientation.signs 0 box27136_7_gram28_left

def box27136_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram28_left 0 0 4 7 (-43996070599841) false).map Grid.toRows)
def box27136_7_gram29_left : Option (Grid 12) := box27136_7_gram29_leftRows.map Grid.ofRows
theorem box27136_7_gram29_left_eq : splitChild? row27136Orientation.signs box27136_7_gram28_left 0 0 4 7 (-43996070599841) false = box27136_7_gram29_left := by decide +kernel

def box27136_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_7_gram28_left 0 0 4 7 (-43996070599841) true).map Grid.toRows)
def box27136_7_gram29_right : Option (Grid 12) := box27136_7_gram29_rightRows.map Grid.ofRows
theorem box27136_7_gram29_right_eq : splitChild? row27136Orientation.signs box27136_7_gram28_left 0 0 4 7 (-43996070599841) true = box27136_7_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
