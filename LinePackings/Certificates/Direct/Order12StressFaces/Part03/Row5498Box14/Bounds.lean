module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5498_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box5498_14_start : Option (Grid 12) := box5498_14_startRows.map Grid.ofRows
theorem box5498_14_start_eq : (some (angleStart row5498Pattern row5498Cuts (208959985835573, 209329421742506))) = box5498_14_start := by decide +kernel

def box5498_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_start.bind (run row5498Orientation.signs 8 0xb16371633261213032612130321076b332612130a3b783b7b376b49575a476b3326121303210))).map Grid.toRows)
def box5498_14_gram0_run0 : Option (Grid 12) := box5498_14_gram0_run0Rows.map Grid.ofRows
theorem box5498_14_gram0_run0_eq : (box5498_14_start.bind (run row5498Orientation.signs 8 0xb16371633261213032612130321076b332612130a3b783b7b376b49575a476b3326121303210)) = box5498_14_gram0_run0 := by decide +kernel

def box5498_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram0_run0.bind (run row5498Orientation.signs 8 0xb16371633261213032612130321076b332612130a3b7))).map Grid.toRows)
def box5498_14_gram0_run8 : Option (Grid 12) := box5498_14_gram0_run8Rows.map Grid.ofRows
theorem box5498_14_gram0_run8_eq : (box5498_14_gram0_run0.bind (run row5498Orientation.signs 8 0xb16371633261213032612130321076b332612130a3b7)) = box5498_14_gram0_run8 := by decide +kernel

def box5498_14_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram0_run8.bind (run row5498Orientation.signs 3 0xb16371633261))).map Grid.toRows)
def box5498_14_gram0_run16 : Option (Grid 12) := box5498_14_gram0_run16Rows.map Grid.ofRows
theorem box5498_14_gram0_run16_eq : (box5498_14_gram0_run8.bind (run row5498Orientation.signs 3 0xb16371633261)) = box5498_14_gram0_run16 := by decide +kernel

theorem box5498_14_gram0_run : box5498_14_start.bind (run row5498Orientation.signs 19 0xb16371633261213032612130321076b332612130a3b783b7b376b49575a476b3326121303210) = box5498_14_gram0_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0xb16371633261213032612130321076b332612130a3b783b7b376b49575a476b3326121303210 box5498_14_gram0_run0_eq (run_from_eq row5498Orientation.signs 8 3 0xb16371633261213032612130321076b332612130a3b7 box5498_14_gram0_run8_eq (box5498_14_gram0_run16_eq))

def box5498_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram0_run16 0 0 2 8 (-119053892000608) false).map Grid.toRows)
def box5498_14_gram0_left : Option (Grid 12) := box5498_14_gram0_leftRows.map Grid.ofRows
theorem box5498_14_gram0_left_eq : splitChild? row5498Orientation.signs box5498_14_gram0_run16 0 0 2 8 (-119053892000608) false = box5498_14_gram0_left := by decide +kernel

def box5498_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram0_run16 0 0 2 8 (-119053892000608) true).map Grid.toRows)
def box5498_14_gram0_right : Option (Grid 12) := box5498_14_gram0_rightRows.map Grid.ofRows
theorem box5498_14_gram0_right_eq : splitChild? row5498Orientation.signs box5498_14_gram0_run16 0 0 2 8 (-119053892000608) true = box5498_14_gram0_right := by decide +kernel

def box5498_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram0_left.bind (run row5498Orientation.signs 8 0x60323210213032613210726321303210326121303210))).map Grid.toRows)
def box5498_14_gram1_run0 : Option (Grid 12) := box5498_14_gram1_run0Rows.map Grid.ofRows
theorem box5498_14_gram1_run0_eq : (box5498_14_gram0_left.bind (run row5498Orientation.signs 8 0x60323210213032613210726321303210326121303210)) = box5498_14_gram1_run0 := by decide +kernel

def box5498_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram1_run0.bind (run row5498Orientation.signs 3 0x603232102130))).map Grid.toRows)
def box5498_14_gram1_run8 : Option (Grid 12) := box5498_14_gram1_run8Rows.map Grid.ofRows
theorem box5498_14_gram1_run8_eq : (box5498_14_gram1_run0.bind (run row5498Orientation.signs 3 0x603232102130)) = box5498_14_gram1_run8 := by decide +kernel

theorem box5498_14_gram1_run : box5498_14_gram0_left.bind (run row5498Orientation.signs 11 0x60323210213032613210726321303210326121303210) = box5498_14_gram1_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x60323210213032613210726321303210326121303210 box5498_14_gram1_run0_eq (box5498_14_gram1_run8_eq)

def box5498_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_run8 0 0 3 8 (115280204358797) false).map Grid.toRows)
def box5498_14_gram1_left : Option (Grid 12) := box5498_14_gram1_leftRows.map Grid.ofRows
theorem box5498_14_gram1_left_eq : splitChild? row5498Orientation.signs box5498_14_gram1_run8 0 0 3 8 (115280204358797) false = box5498_14_gram1_left := by decide +kernel

def box5498_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram1_run8 0 0 3 8 (115280204358797) true).map Grid.toRows)
def box5498_14_gram1_right : Option (Grid 12) := box5498_14_gram1_rightRows.map Grid.ofRows
theorem box5498_14_gram1_right_eq : splitChild? row5498Orientation.signs box5498_14_gram1_run8 0 0 3 8 (115280204358797) true = box5498_14_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
