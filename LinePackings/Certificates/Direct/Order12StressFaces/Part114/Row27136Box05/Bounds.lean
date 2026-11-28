module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27136_5_start : Option (Grid 12) := box27136_5_startRows.map Grid.ofRows
theorem box27136_5_start_eq : (some (angleStart row27136Pattern row27136Cuts (205635062673177, 206004498580110))) = box27136_5_start := by decide +kernel

def box27136_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_start.bind (run row27136Orientation.signs 15 0x92767692321092767692213032106497429754a3ba53a043904121303210))).map Grid.toRows)
def box27136_5_gram0_run0 : Option (Grid 12) := box27136_5_gram0_run0Rows.map Grid.ofRows
theorem box27136_5_gram0_run0_eq : (box27136_5_start.bind (run row27136Orientation.signs 15 0x92767692321092767692213032106497429754a3ba53a043904121303210)) = box27136_5_gram0_run0 := by decide +kernel

theorem box27136_5_gram0_run : box27136_5_start.bind (run row27136Orientation.signs 15 0x92767692321092767692213032106497429754a3ba53a043904121303210) = box27136_5_gram0_run0 :=
  box27136_5_gram0_run0_eq

def box27136_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram0_run0 0 0 4 7 (-111810604827335) false).map Grid.toRows)
def box27136_5_gram0_left : Option (Grid 12) := box27136_5_gram0_leftRows.map Grid.ofRows
theorem box27136_5_gram0_left_eq : splitChild? row27136Orientation.signs box27136_5_gram0_run0 0 0 4 7 (-111810604827335) false = box27136_5_gram0_left := by decide +kernel

def box27136_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram0_run0 0 0 4 7 (-111810604827335) true).map Grid.toRows)
def box27136_5_gram0_right : Option (Grid 12) := box27136_5_gram0_rightRows.map Grid.ofRows
theorem box27136_5_gram0_right_eq : splitChild? row27136Orientation.signs box27136_5_gram0_run0 0 0 4 7 (-111810604827335) true = box27136_5_gram0_right := by decide +kernel

def box27136_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_5_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
def box27136_5_gram2_run0 : Option (Grid 12) := box27136_5_gram2_run0Rows.map Grid.ofRows
theorem box27136_5_gram2_run0_eq : (box27136_5_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_5_gram2_run0 := by decide +kernel

theorem box27136_5_gram2_run : box27136_5_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_5_gram2_run0 :=
  box27136_5_gram2_run0_eq

def box27136_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram2_run0 0 0 3 7 (114756288986714) false).map Grid.toRows)
def box27136_5_gram2_left : Option (Grid 12) := box27136_5_gram2_leftRows.map Grid.ofRows
theorem box27136_5_gram2_left_eq : splitChild? row27136Orientation.signs box27136_5_gram2_run0 0 0 3 7 (114756288986714) false = box27136_5_gram2_left := by decide +kernel

def box27136_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram2_run0 0 0 3 7 (114756288986714) true).map Grid.toRows)
def box27136_5_gram2_right : Option (Grid 12) := box27136_5_gram2_rightRows.map Grid.ofRows
theorem box27136_5_gram2_right_eq : splitChild? row27136Orientation.signs box27136_5_gram2_run0 0 0 3 7 (114756288986714) true = box27136_5_gram2_right := by decide +kernel

theorem box27136_5_gram14_run : box27136_5_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_5_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_5_gram2_right

def box27136_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram2_right 0 0 4 7 (-65397079532511) false).map Grid.toRows)
def box27136_5_gram14_left : Option (Grid 12) := box27136_5_gram14_leftRows.map Grid.ofRows
theorem box27136_5_gram14_left_eq : splitChild? row27136Orientation.signs box27136_5_gram2_right 0 0 4 7 (-65397079532511) false = box27136_5_gram14_left := by decide +kernel

def box27136_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_5_gram2_right 0 0 4 7 (-65397079532511) true).map Grid.toRows)
def box27136_5_gram14_right : Option (Grid 12) := box27136_5_gram14_rightRows.map Grid.ofRows
theorem box27136_5_gram14_right_eq : splitChild? row27136Orientation.signs box27136_5_gram2_right 0 0 4 7 (-65397079532511) true = box27136_5_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
