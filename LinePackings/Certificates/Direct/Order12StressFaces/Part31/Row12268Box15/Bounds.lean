module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12268 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12268_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12268Pattern row12268Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12268_15_start : Option (Grid 12) := box12268_15_startRows.map Grid.ofRows
theorem box12268_15_start_eq : (some (angleStart row12268Pattern row12268Cuts (209329421742506, 209698857649439))) = box12268_15_start := by decide +kernel

def box12268_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_start.bind (run row12268Orientation.signs 13 0x32102130321082b5b2a521303210213074b9a3b7b3758753a7b2))).map Grid.toRows)
def box12268_15_gram0_run0 : Option (Grid 12) := box12268_15_gram0_run0Rows.map Grid.ofRows
theorem box12268_15_gram0_run0_eq : (box12268_15_start.bind (run row12268Orientation.signs 13 0x32102130321082b5b2a521303210213074b9a3b7b3758753a7b2)) = box12268_15_gram0_run0 := by decide +kernel

theorem box12268_15_gram0_run : box12268_15_start.bind (run row12268Orientation.signs 13 0x32102130321082b5b2a521303210213074b9a3b7b3758753a7b2) = box12268_15_gram0_run0 :=
  box12268_15_gram0_run0_eq

def box12268_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram0_run0 0 0 6 8 (-115344141586572) false).map Grid.toRows)
def box12268_15_gram0_left : Option (Grid 12) := box12268_15_gram0_leftRows.map Grid.ofRows
theorem box12268_15_gram0_left_eq : splitChild? row12268Orientation.signs box12268_15_gram0_run0 0 0 6 8 (-115344141586572) false = box12268_15_gram0_left := by decide +kernel

def box12268_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram0_run0 0 0 6 8 (-115344141586572) true).map Grid.toRows)
def box12268_15_gram0_right : Option (Grid 12) := box12268_15_gram0_rightRows.map Grid.ofRows
theorem box12268_15_gram0_right_eq : splitChild? row12268Orientation.signs box12268_15_gram0_run0 0 0 6 8 (-115344141586572) true = box12268_15_gram0_right := by decide +kernel

theorem box12268_15_gram2_run : box12268_15_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram0_right

def box12268_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram0_right 0 0 6 11 (-114391044435157) false).map Grid.toRows)
def box12268_15_gram2_left : Option (Grid 12) := box12268_15_gram2_leftRows.map Grid.ofRows
theorem box12268_15_gram2_left_eq : splitChild? row12268Orientation.signs box12268_15_gram0_right 0 0 6 11 (-114391044435157) false = box12268_15_gram2_left := by decide +kernel

def box12268_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram0_right 0 0 6 11 (-114391044435157) true).map Grid.toRows)
def box12268_15_gram2_right : Option (Grid 12) := box12268_15_gram2_rightRows.map Grid.ofRows
theorem box12268_15_gram2_right_eq : splitChild? row12268Orientation.signs box12268_15_gram0_right 0 0 6 11 (-114391044435157) true = box12268_15_gram2_right := by decide +kernel

theorem box12268_15_gram12_run : box12268_15_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram2_right

def box12268_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram2_right 0 0 6 8 (-72610256770087) false).map Grid.toRows)
def box12268_15_gram12_left : Option (Grid 12) := box12268_15_gram12_leftRows.map Grid.ofRows
theorem box12268_15_gram12_left_eq : splitChild? row12268Orientation.signs box12268_15_gram2_right 0 0 6 8 (-72610256770087) false = box12268_15_gram12_left := by decide +kernel

def box12268_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram2_right 0 0 6 8 (-72610256770087) true).map Grid.toRows)
def box12268_15_gram12_right : Option (Grid 12) := box12268_15_gram12_rightRows.map Grid.ofRows
theorem box12268_15_gram12_right_eq : splitChild? row12268Orientation.signs box12268_15_gram2_right 0 0 6 8 (-72610256770087) true = box12268_15_gram12_right := by decide +kernel

theorem box12268_15_gram24_run : box12268_15_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_15_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_15_gram12_right

def box12268_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram12_right 0 0 6 11 (-72133708194380) false).map Grid.toRows)
def box12268_15_gram24_left : Option (Grid 12) := box12268_15_gram24_leftRows.map Grid.ofRows
theorem box12268_15_gram24_left_eq : splitChild? row12268Orientation.signs box12268_15_gram12_right 0 0 6 11 (-72133708194380) false = box12268_15_gram24_left := by decide +kernel

def box12268_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram12_right 0 0 6 11 (-72133708194380) true).map Grid.toRows)
def box12268_15_gram24_right : Option (Grid 12) := box12268_15_gram24_rightRows.map Grid.ofRows
theorem box12268_15_gram24_right_eq : splitChild? row12268Orientation.signs box12268_15_gram12_right 0 0 6 11 (-72133708194380) true = box12268_15_gram24_right := by decide +kernel

def box12268_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_15_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
def box12268_15_gram25_run0 : Option (Grid 12) := box12268_15_gram25_run0Rows.map Grid.ofRows
theorem box12268_15_gram25_run0_eq : (box12268_15_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386)) = box12268_15_gram25_run0 := by decide +kernel

theorem box12268_15_gram25_run : box12268_15_gram24_left.bind (run row12268Orientation.signs 2 0xa7b6b386) = box12268_15_gram25_run0 :=
  box12268_15_gram25_run0_eq

def box12268_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram25_run0 0 0 6 8 (-51243314361845) false).map Grid.toRows)
def box12268_15_gram25_left : Option (Grid 12) := box12268_15_gram25_leftRows.map Grid.ofRows
theorem box12268_15_gram25_left_eq : splitChild? row12268Orientation.signs box12268_15_gram25_run0 0 0 6 8 (-51243314361845) false = box12268_15_gram25_left := by decide +kernel

def box12268_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_15_gram25_run0 0 0 6 8 (-51243314361845) true).map Grid.toRows)
def box12268_15_gram25_right : Option (Grid 12) := box12268_15_gram25_rightRows.map Grid.ofRows
theorem box12268_15_gram25_right_eq : splitChild? row12268Orientation.signs box12268_15_gram25_run0 0 0 6 8 (-51243314361845) true = box12268_15_gram25_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
