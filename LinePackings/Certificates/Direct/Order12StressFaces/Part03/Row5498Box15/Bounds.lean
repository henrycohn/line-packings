module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5498_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box5498_15_start : Option (Grid 12) := box5498_15_startRows.map Grid.ofRows
theorem box5498_15_start_eq : (some (angleStart row5498Pattern row5498Cuts (209329421742506, 209698857649439))) = box5498_15_start := by decide +kernel

def box5498_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b332612130b37676b3a8b7a3b783b7b376b49575a4))).map Grid.toRows)
def box5498_15_gram0_run0 : Option (Grid 12) := box5498_15_gram0_run0Rows.map Grid.ofRows
theorem box5498_15_gram0_run0_eq : (box5498_15_start.bind (run row5498Orientation.signs 8 0xb163716332612130321076b332612130b37676b3a8b7a3b783b7b376b49575a4)) = box5498_15_gram0_run0 := by decide +kernel

def box5498_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram0_run0.bind (run row5498Orientation.signs 8 0xb163716332612130321076b332612130))).map Grid.toRows)
def box5498_15_gram0_run8 : Option (Grid 12) := box5498_15_gram0_run8Rows.map Grid.ofRows
theorem box5498_15_gram0_run8_eq : (box5498_15_gram0_run0.bind (run row5498Orientation.signs 8 0xb163716332612130321076b332612130)) = box5498_15_gram0_run8 := by decide +kernel

theorem box5498_15_gram0_run : box5498_15_start.bind (run row5498Orientation.signs 16 0xb163716332612130321076b332612130b37676b3a8b7a3b783b7b376b49575a4) = box5498_15_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0xb163716332612130321076b332612130b37676b3a8b7a3b783b7b376b49575a4 box5498_15_gram0_run0_eq (box5498_15_gram0_run8_eq)

def box5498_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram0_run8 0 0 2 8 (-119787614801521) false).map Grid.toRows)
def box5498_15_gram0_left : Option (Grid 12) := box5498_15_gram0_leftRows.map Grid.ofRows
theorem box5498_15_gram0_left_eq : splitChild? row5498Orientation.signs box5498_15_gram0_run8 0 0 2 8 (-119787614801521) false = box5498_15_gram0_left := by decide +kernel

def box5498_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram0_run8 0 0 2 8 (-119787614801521) true).map Grid.toRows)
def box5498_15_gram0_right : Option (Grid 12) := box5498_15_gram0_rightRows.map Grid.ofRows
theorem box5498_15_gram0_right_eq : splitChild? row5498Orientation.signs box5498_15_gram0_run8 0 0 2 8 (-119787614801521) true = box5498_15_gram0_right := by decide +kernel

def box5498_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram0_left.bind (run row5498Orientation.signs 8 0x21303210603232612130321072633261213032103261213032103261213032103261213032102130))).map Grid.toRows)
def box5498_15_gram1_run0 : Option (Grid 12) := box5498_15_gram1_run0Rows.map Grid.ofRows
theorem box5498_15_gram1_run0_eq : (box5498_15_gram0_left.bind (run row5498Orientation.signs 8 0x21303210603232612130321072633261213032103261213032103261213032103261213032102130)) = box5498_15_gram1_run0 := by decide +kernel

def box5498_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram1_run0.bind (run row5498Orientation.signs 8 0x213032106032326121303210726332612130321032612130))).map Grid.toRows)
def box5498_15_gram1_run8 : Option (Grid 12) := box5498_15_gram1_run8Rows.map Grid.ofRows
theorem box5498_15_gram1_run8_eq : (box5498_15_gram1_run0.bind (run row5498Orientation.signs 8 0x213032106032326121303210726332612130321032612130)) = box5498_15_gram1_run8 := by decide +kernel

def box5498_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram1_run8.bind (run row5498Orientation.signs 4 0x2130321060323261))).map Grid.toRows)
def box5498_15_gram1_run16 : Option (Grid 12) := box5498_15_gram1_run16Rows.map Grid.ofRows
theorem box5498_15_gram1_run16_eq : (box5498_15_gram1_run8.bind (run row5498Orientation.signs 4 0x2130321060323261)) = box5498_15_gram1_run16 := by decide +kernel

theorem box5498_15_gram1_run : box5498_15_gram0_left.bind (run row5498Orientation.signs 20 0x21303210603232612130321072633261213032103261213032103261213032103261213032102130) = box5498_15_gram1_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x21303210603232612130321072633261213032103261213032103261213032103261213032102130 box5498_15_gram1_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x213032106032326121303210726332612130321032612130 box5498_15_gram1_run8_eq (box5498_15_gram1_run16_eq))

def box5498_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_run16 0 0 3 8 (115344141586572) false).map Grid.toRows)
def box5498_15_gram1_left : Option (Grid 12) := box5498_15_gram1_leftRows.map Grid.ofRows
theorem box5498_15_gram1_left_eq : splitChild? row5498Orientation.signs box5498_15_gram1_run16 0 0 3 8 (115344141586572) false = box5498_15_gram1_left := by decide +kernel

def box5498_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_run16 0 0 3 8 (115344141586572) true).map Grid.toRows)
def box5498_15_gram1_right : Option (Grid 12) := box5498_15_gram1_rightRows.map Grid.ofRows
theorem box5498_15_gram1_right_eq : splitChild? row5498Orientation.signs box5498_15_gram1_run16 0 0 3 8 (115344141586572) true = box5498_15_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
