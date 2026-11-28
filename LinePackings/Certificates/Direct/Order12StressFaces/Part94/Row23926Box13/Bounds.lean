module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23926_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23926_13_start : Option (Grid 12) := box23926_13_startRows.map Grid.ofRows
theorem box23926_13_start_eq : (some (angleStart row23926Pattern row23926Cuts (209329421742506, 209698857649439))) = box23926_13_start := by decide +kernel

def box23926_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_13_start.bind (run row23926Orientation.signs 8 0xb15250212130321042b6216021303210))).map Grid.toRows)
def box23926_13_gram0_run0 : Option (Grid 12) := box23926_13_gram0_run0Rows.map Grid.ofRows
theorem box23926_13_gram0_run0_eq : (box23926_13_start.bind (run row23926Orientation.signs 8 0xb15250212130321042b6216021303210)) = box23926_13_gram0_run0 := by decide +kernel

theorem box23926_13_gram0_run : box23926_13_start.bind (run row23926Orientation.signs 8 0xb15250212130321042b6216021303210) = box23926_13_gram0_run0 :=
  box23926_13_gram0_run0_eq

def box23926_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram0_run0 0 0 0 5 (171001724002343) false).map Grid.toRows)
def box23926_13_gram0_left : Option (Grid 12) := box23926_13_gram0_leftRows.map Grid.ofRows
theorem box23926_13_gram0_left_eq : splitChild? row23926Orientation.signs box23926_13_gram0_run0 0 0 0 5 (171001724002343) false = box23926_13_gram0_left := by decide +kernel

def box23926_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram0_run0 0 0 0 5 (171001724002343) true).map Grid.toRows)
def box23926_13_gram0_right : Option (Grid 12) := box23926_13_gram0_rightRows.map Grid.ofRows
theorem box23926_13_gram0_right_eq : splitChild? row23926Orientation.signs box23926_13_gram0_run0 0 0 0 5 (171001724002343) true = box23926_13_gram0_right := by decide +kernel

def box23926_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_13_gram0_right.bind (run row23926Orientation.signs 1 0xb051))).map Grid.toRows)
def box23926_13_gram2_run0 : Option (Grid 12) := box23926_13_gram2_run0Rows.map Grid.ofRows
theorem box23926_13_gram2_run0_eq : (box23926_13_gram0_right.bind (run row23926Orientation.signs 1 0xb051)) = box23926_13_gram2_run0 := by decide +kernel

theorem box23926_13_gram2_run : box23926_13_gram0_right.bind (run row23926Orientation.signs 1 0xb051) = box23926_13_gram2_run0 :=
  box23926_13_gram2_run0_eq

def box23926_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram2_run0 0 0 0 5 (190350290825891) false).map Grid.toRows)
def box23926_13_gram2_left : Option (Grid 12) := box23926_13_gram2_leftRows.map Grid.ofRows
theorem box23926_13_gram2_left_eq : splitChild? row23926Orientation.signs box23926_13_gram2_run0 0 0 0 5 (190350290825891) false = box23926_13_gram2_left := by decide +kernel

def box23926_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram2_run0 0 0 0 5 (190350290825891) true).map Grid.toRows)
def box23926_13_gram2_right : Option (Grid 12) := box23926_13_gram2_rightRows.map Grid.ofRows
theorem box23926_13_gram2_right_eq : splitChild? row23926Orientation.signs box23926_13_gram2_run0 0 0 0 5 (190350290825891) true = box23926_13_gram2_right := by decide +kernel

def box23926_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_13_gram2_right.bind (run row23926Orientation.signs 2 0x54606052))).map Grid.toRows)
def box23926_13_gram10_run0 : Option (Grid 12) := box23926_13_gram10_run0Rows.map Grid.ofRows
theorem box23926_13_gram10_run0_eq : (box23926_13_gram2_right.bind (run row23926Orientation.signs 2 0x54606052)) = box23926_13_gram10_run0 := by decide +kernel

theorem box23926_13_gram10_run : box23926_13_gram2_right.bind (run row23926Orientation.signs 2 0x54606052) = box23926_13_gram10_run0 :=
  box23926_13_gram10_run0_eq

def box23926_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram10_run0 0 0 0 5 (200024574237665) false).map Grid.toRows)
def box23926_13_gram10_left : Option (Grid 12) := box23926_13_gram10_leftRows.map Grid.ofRows
theorem box23926_13_gram10_left_eq : splitChild? row23926Orientation.signs box23926_13_gram10_run0 0 0 0 5 (200024574237665) false = box23926_13_gram10_left := by decide +kernel

def box23926_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_13_gram10_run0 0 0 0 5 (200024574237665) true).map Grid.toRows)
def box23926_13_gram10_right : Option (Grid 12) := box23926_13_gram10_rightRows.map Grid.ofRows
theorem box23926_13_gram10_right_eq : splitChild? row23926Orientation.signs box23926_13_gram10_run0 0 0 0 5 (200024574237665) true = box23926_13_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
