module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (198946249656300, 199376114722296)))).map Grid.toRows)
def box17503_11_start : Option (Grid 11) := box17503_11_startRows.map Grid.ofRows
theorem box17503_11_start_eq : (some (angleStart row17503Pattern row17503Cuts (198946249656300, 199376114722296))) = box17503_11_start := by decide +kernel

def box17503_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321021303210403121303210))).map Grid.toRows)
def box17503_11_gram0_run0 : Option (Grid 11) := box17503_11_gram0_run0Rows.map Grid.ofRows
theorem box17503_11_gram0_run0_eq : (box17503_11_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321021303210403121303210)) = box17503_11_gram0_run0 := by decide +kernel

def box17503_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram0_run0.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130))).map Grid.toRows)
def box17503_11_gram0_run8 : Option (Grid 11) := box17503_11_gram0_run8Rows.map Grid.ofRows
theorem box17503_11_gram0_run8_eq : (box17503_11_gram0_run0.bind (run row17503Orientation.signs 8 0x61202130321021303210213032102130)) = box17503_11_gram0_run8 := by decide +kernel

theorem box17503_11_gram0_run : box17503_11_start.bind (run row17503Orientation.signs 16 0x6120213032102130321021303210213032102130321021303210403121303210) = box17503_11_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6120213032102130321021303210213032102130321021303210403121303210 box17503_11_gram0_run0_eq (box17503_11_gram0_run8_eq)

def box17503_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram0_run8 0 0 1 10 (99565591750783) false).map Grid.toRows)
def box17503_11_gram0_left : Option (Grid 11) := box17503_11_gram0_leftRows.map Grid.ofRows
theorem box17503_11_gram0_left_eq : splitChild? row17503Orientation.signs box17503_11_gram0_run8 0 0 1 10 (99565591750783) false = box17503_11_gram0_left := by decide +kernel

def box17503_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram0_run8 0 0 1 10 (99565591750783) true).map Grid.toRows)
def box17503_11_gram0_right : Option (Grid 11) := box17503_11_gram0_rightRows.map Grid.ofRows
theorem box17503_11_gram0_right_eq : splitChild? row17503Orientation.signs box17503_11_gram0_run8 0 0 1 10 (99565591750783) true = box17503_11_gram0_right := by decide +kernel

theorem box17503_11_gram1_run : box17503_11_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram0_left

def box17503_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram0_left 0 0 8 10 (-99565591750783) false).map Grid.toRows)
def box17503_11_gram1_left : Option (Grid 11) := box17503_11_gram1_leftRows.map Grid.ofRows
theorem box17503_11_gram1_left_eq : splitChild? row17503Orientation.signs box17503_11_gram0_left 0 0 8 10 (-99565591750783) false = box17503_11_gram1_left := by decide +kernel

def box17503_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram0_left 0 0 8 10 (-99565591750783) true).map Grid.toRows)
def box17503_11_gram1_right : Option (Grid 11) := box17503_11_gram1_rightRows.map Grid.ofRows
theorem box17503_11_gram1_right_eq : splitChild? row17503Orientation.signs box17503_11_gram0_left 0 0 8 10 (-99565591750783) true = box17503_11_gram1_right := by decide +kernel

def box17503_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_11_gram2_run0 : Option (Grid 11) := box17503_11_gram2_run0Rows.map Grid.ofRows
theorem box17503_11_gram2_run0_eq : (box17503_11_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_11_gram2_run0 := by decide +kernel

theorem box17503_11_gram2_run : box17503_11_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_11_gram2_run0 :=
  box17503_11_gram2_run0_eq

def box17503_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2_run0 0 0 1 8 (102504635349274) false).map Grid.toRows)
def box17503_11_gram2_left : Option (Grid 11) := box17503_11_gram2_leftRows.map Grid.ofRows
theorem box17503_11_gram2_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2_run0 0 0 1 8 (102504635349274) false = box17503_11_gram2_left := by decide +kernel

def box17503_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2_run0 0 0 1 8 (102504635349274) true).map Grid.toRows)
def box17503_11_gram2_right : Option (Grid 11) := box17503_11_gram2_rightRows.map Grid.ofRows
theorem box17503_11_gram2_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2_run0 0 0 1 8 (102504635349274) true = box17503_11_gram2_right := by decide +kernel

theorem box17503_11_gram42_run : box17503_11_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram2_right

def box17503_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2_right 0 0 1 10 (49660330265026) false).map Grid.toRows)
def box17503_11_gram42_left : Option (Grid 11) := box17503_11_gram42_leftRows.map Grid.ofRows
theorem box17503_11_gram42_left_eq : splitChild? row17503Orientation.signs box17503_11_gram2_right 0 0 1 10 (49660330265026) false = box17503_11_gram42_left := by decide +kernel

def box17503_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram2_right 0 0 1 10 (49660330265026) true).map Grid.toRows)
def box17503_11_gram42_right : Option (Grid 11) := box17503_11_gram42_rightRows.map Grid.ofRows
theorem box17503_11_gram42_right_eq : splitChild? row17503Orientation.signs box17503_11_gram2_right 0 0 1 10 (49660330265026) true = box17503_11_gram42_right := by decide +kernel

theorem box17503_11_gram43_run : box17503_11_gram42_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram42_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram42_left

def box17503_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram42_left 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram43_left : Option (Grid 11) := box17503_11_gram43_leftRows.map Grid.ofRows
theorem box17503_11_gram43_left_eq : splitChild? row17503Orientation.signs box17503_11_gram42_left 0 0 8 10 (-149470853236540) false = box17503_11_gram43_left := by decide +kernel

def box17503_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram42_left 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram43_right : Option (Grid 11) := box17503_11_gram43_rightRows.map Grid.ofRows
theorem box17503_11_gram43_right_eq : splitChild? row17503Orientation.signs box17503_11_gram42_left 0 0 8 10 (-149470853236540) true = box17503_11_gram43_right := by decide +kernel

def box17503_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram43_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5))).map Grid.toRows)
def box17503_11_gram44_run0 : Option (Grid 11) := box17503_11_gram44_run0Rows.map Grid.ofRows
theorem box17503_11_gram44_run0_eq : (box17503_11_gram43_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5)) = box17503_11_gram44_run0 := by decide +kernel

def box17503_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram44_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_11_gram44_run8 : Option (Grid 11) := box17503_11_gram44_run8Rows.map Grid.ofRows
theorem box17503_11_gram44_run8_eq : (box17503_11_gram44_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_11_gram44_run8 := by decide +kernel

theorem box17503_11_gram44_run : box17503_11_gram43_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5) = box17503_11_gram44_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28584a5 box17503_11_gram44_run0_eq (box17503_11_gram44_run8_eq)

def box17503_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram44_run8 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram44_left : Option (Grid 11) := box17503_11_gram44_leftRows.map Grid.ofRows
theorem box17503_11_gram44_left_eq : splitChild? row17503Orientation.signs box17503_11_gram44_run8 0 0 1 8 (150940375035785) false = box17503_11_gram44_left := by decide +kernel

def box17503_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram44_run8 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram44_right : Option (Grid 11) := box17503_11_gram44_rightRows.map Grid.ofRows
theorem box17503_11_gram44_right_eq : splitChild? row17503Orientation.signs box17503_11_gram44_run8 0 0 1 8 (150940375035785) true = box17503_11_gram44_right := by decide +kernel

theorem box17503_11_gram158_run : box17503_11_gram42_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram42_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram42_right

def box17503_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram42_right 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram158_left : Option (Grid 11) := box17503_11_gram158_leftRows.map Grid.ofRows
theorem box17503_11_gram158_left_eq : splitChild? row17503Orientation.signs box17503_11_gram42_right 0 0 8 10 (-149470853236540) false = box17503_11_gram158_left := by decide +kernel

def box17503_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram42_right 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram158_right : Option (Grid 11) := box17503_11_gram158_rightRows.map Grid.ofRows
theorem box17503_11_gram158_right_eq : splitChild? row17503Orientation.signs box17503_11_gram42_right 0 0 8 10 (-149470853236540) true = box17503_11_gram158_right := by decide +kernel

def box17503_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram158_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_11_gram159_run0 : Option (Grid 11) := box17503_11_gram159_run0Rows.map Grid.ofRows
theorem box17503_11_gram159_run0_eq : (box17503_11_gram158_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_11_gram159_run0 := by decide +kernel

theorem box17503_11_gram159_run : box17503_11_gram158_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_11_gram159_run0 :=
  box17503_11_gram159_run0_eq

def box17503_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram159_run0 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram159_left : Option (Grid 11) := box17503_11_gram159_leftRows.map Grid.ofRows
theorem box17503_11_gram159_left_eq : splitChild? row17503Orientation.signs box17503_11_gram159_run0 0 0 1 8 (150940375035785) false = box17503_11_gram159_left := by decide +kernel

def box17503_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram159_run0 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram159_right : Option (Grid 11) := box17503_11_gram159_rightRows.map Grid.ofRows
theorem box17503_11_gram159_right_eq : splitChild? row17503Orientation.signs box17503_11_gram159_run0 0 0 1 8 (150940375035785) true = box17503_11_gram159_right := by decide +kernel

theorem box17503_11_gram160_run : box17503_11_gram159_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram159_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram159_left

def box17503_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram159_left 0 0 1 10 (74612961007904) false).map Grid.toRows)
def box17503_11_gram160_left : Option (Grid 11) := box17503_11_gram160_leftRows.map Grid.ofRows
theorem box17503_11_gram160_left_eq : splitChild? row17503Orientation.signs box17503_11_gram159_left 0 0 1 10 (74612961007904) false = box17503_11_gram160_left := by decide +kernel

def box17503_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram159_left 0 0 1 10 (74612961007904) true).map Grid.toRows)
def box17503_11_gram160_right : Option (Grid 11) := box17503_11_gram160_rightRows.map Grid.ofRows
theorem box17503_11_gram160_right_eq : splitChild? row17503Orientation.signs box17503_11_gram159_left 0 0 1 10 (74612961007904) true = box17503_11_gram160_right := by decide +kernel

def box17503_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram160_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
def box17503_11_gram196_run0 : Option (Grid 11) := box17503_11_gram196_run0Rows.map Grid.ofRows
theorem box17503_11_gram196_run0_eq : (box17503_11_gram160_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_11_gram196_run0 := by decide +kernel

theorem box17503_11_gram196_run : box17503_11_gram160_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_11_gram196_run0 :=
  box17503_11_gram196_run0_eq

def box17503_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram196_run0 0 0 8 10 (-174423483979418) false).map Grid.toRows)
def box17503_11_gram196_left : Option (Grid 11) := box17503_11_gram196_leftRows.map Grid.ofRows
theorem box17503_11_gram196_left_eq : splitChild? row17503Orientation.signs box17503_11_gram196_run0 0 0 8 10 (-174423483979418) false = box17503_11_gram196_left := by decide +kernel

def box17503_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram196_run0 0 0 8 10 (-174423483979418) true).map Grid.toRows)
def box17503_11_gram196_right : Option (Grid 11) := box17503_11_gram196_rightRows.map Grid.ofRows
theorem box17503_11_gram196_right_eq : splitChild? row17503Orientation.signs box17503_11_gram196_run0 0 0 8 10 (-174423483979418) true = box17503_11_gram196_right := by decide +kernel

theorem box17503_11_gram286_run : box17503_11_gram158_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram158_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram158_right

def box17503_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram158_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram286_left : Option (Grid 11) := box17503_11_gram286_leftRows.map Grid.ofRows
theorem box17503_11_gram286_left_eq : splitChild? row17503Orientation.signs box17503_11_gram158_right 0 0 1 8 (150940375035785) false = box17503_11_gram286_left := by decide +kernel

def box17503_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram158_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram286_right : Option (Grid 11) := box17503_11_gram286_rightRows.map Grid.ofRows
theorem box17503_11_gram286_right_eq : splitChild? row17503Orientation.signs box17503_11_gram158_right 0 0 1 8 (150940375035785) true = box17503_11_gram286_right := by decide +kernel

def box17503_11_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram286_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram322_run0 : Option (Grid 11) := box17503_11_gram322_run0Rows.map Grid.ofRows
theorem box17503_11_gram322_run0_eq : (box17503_11_gram286_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram322_run0 := by decide +kernel

theorem box17503_11_gram322_run : box17503_11_gram286_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram322_run0 :=
  box17503_11_gram322_run0_eq

def box17503_11_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
def box17503_11_gram322_left : Option (Grid 11) := box17503_11_gram322_leftRows.map Grid.ofRows
theorem box17503_11_gram322_left_eq : splitChild? row17503Orientation.signs box17503_11_gram322_run0 0 0 1 10 (74612961007904) false = box17503_11_gram322_left := by decide +kernel

def box17503_11_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
def box17503_11_gram322_right : Option (Grid 11) := box17503_11_gram322_rightRows.map Grid.ofRows
theorem box17503_11_gram322_right_eq : splitChild? row17503Orientation.signs box17503_11_gram322_run0 0 0 1 10 (74612961007904) true = box17503_11_gram322_right := by decide +kernel

theorem box17503_11_gram372_run : box17503_11_gram322_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram322_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram322_right

def box17503_11_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_right 0 0 8 10 (-124518222493662) false).map Grid.toRows)
def box17503_11_gram372_left : Option (Grid 11) := box17503_11_gram372_leftRows.map Grid.ofRows
theorem box17503_11_gram372_left_eq : splitChild? row17503Orientation.signs box17503_11_gram322_right 0 0 8 10 (-124518222493662) false = box17503_11_gram372_left := by decide +kernel

def box17503_11_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram322_right 0 0 8 10 (-124518222493662) true).map Grid.toRows)
def box17503_11_gram372_right : Option (Grid 11) := box17503_11_gram372_rightRows.map Grid.ofRows
theorem box17503_11_gram372_right_eq : splitChild? row17503Orientation.signs box17503_11_gram322_right 0 0 8 10 (-124518222493662) true = box17503_11_gram372_right := by decide +kernel

def box17503_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram372_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_11_gram373_run0 : Option (Grid 11) := box17503_11_gram373_run0Rows.map Grid.ofRows
theorem box17503_11_gram373_run0_eq : (box17503_11_gram372_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram373_run0 := by decide +kernel

theorem box17503_11_gram373_run : box17503_11_gram372_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_11_gram373_run0 :=
  box17503_11_gram373_run0_eq

def box17503_11_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram373_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram373_left : Option (Grid 11) := box17503_11_gram373_leftRows.map Grid.ofRows
theorem box17503_11_gram373_left_eq : splitChild? row17503Orientation.signs box17503_11_gram373_run0 0 0 1 8 (175158244879040) false = box17503_11_gram373_left := by decide +kernel

def box17503_11_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram373_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram373_right : Option (Grid 11) := box17503_11_gram373_rightRows.map Grid.ofRows
theorem box17503_11_gram373_right_eq : splitChild? row17503Orientation.signs box17503_11_gram373_run0 0 0 1 8 (175158244879040) true = box17503_11_gram373_right := by decide +kernel

theorem box17503_11_gram408_run : box17503_11_gram372_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram372_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram372_right

def box17503_11_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram372_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram408_left : Option (Grid 11) := box17503_11_gram408_leftRows.map Grid.ofRows
theorem box17503_11_gram408_left_eq : splitChild? row17503Orientation.signs box17503_11_gram372_right 0 0 1 8 (175158244879040) false = box17503_11_gram408_left := by decide +kernel

def box17503_11_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram372_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram408_right : Option (Grid 11) := box17503_11_gram408_rightRows.map Grid.ofRows
theorem box17503_11_gram408_right_eq : splitChild? row17503Orientation.signs box17503_11_gram372_right 0 0 1 8 (175158244879040) true = box17503_11_gram408_right := by decide +kernel

theorem box17503_11_gram453_run : box17503_11_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1_right

def box17503_11_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1_right 0 0 1 8 (102504635349274) false).map Grid.toRows)
def box17503_11_gram453_left : Option (Grid 11) := box17503_11_gram453_leftRows.map Grid.ofRows
theorem box17503_11_gram453_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1_right 0 0 1 8 (102504635349274) false = box17503_11_gram453_left := by decide +kernel

def box17503_11_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1_right 0 0 1 8 (102504635349274) true).map Grid.toRows)
def box17503_11_gram453_right : Option (Grid 11) := box17503_11_gram453_rightRows.map Grid.ofRows
theorem box17503_11_gram453_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1_right 0 0 1 8 (102504635349274) true = box17503_11_gram453_right := by decide +kernel

theorem box17503_11_gram459_run : box17503_11_gram453_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram453_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram453_right

def box17503_11_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram453_right 0 0 1 10 (49660330265026) false).map Grid.toRows)
def box17503_11_gram459_left : Option (Grid 11) := box17503_11_gram459_leftRows.map Grid.ofRows
theorem box17503_11_gram459_left_eq : splitChild? row17503Orientation.signs box17503_11_gram453_right 0 0 1 10 (49660330265026) false = box17503_11_gram459_left := by decide +kernel

def box17503_11_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram453_right 0 0 1 10 (49660330265026) true).map Grid.toRows)
def box17503_11_gram459_right : Option (Grid 11) := box17503_11_gram459_rightRows.map Grid.ofRows
theorem box17503_11_gram459_right_eq : splitChild? row17503Orientation.signs box17503_11_gram453_right 0 0 1 10 (49660330265026) true = box17503_11_gram459_right := by decide +kernel

theorem box17503_11_gram473_run : box17503_11_gram459_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram459_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram459_right

def box17503_11_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram459_right 0 0 8 10 (-49660330265027) false).map Grid.toRows)
def box17503_11_gram473_left : Option (Grid 11) := box17503_11_gram473_leftRows.map Grid.ofRows
theorem box17503_11_gram473_left_eq : splitChild? row17503Orientation.signs box17503_11_gram459_right 0 0 8 10 (-49660330265027) false = box17503_11_gram473_left := by decide +kernel

def box17503_11_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram459_right 0 0 8 10 (-49660330265027) true).map Grid.toRows)
def box17503_11_gram473_right : Option (Grid 11) := box17503_11_gram473_rightRows.map Grid.ofRows
theorem box17503_11_gram473_right_eq : splitChild? row17503Orientation.signs box17503_11_gram459_right 0 0 8 10 (-49660330265027) true = box17503_11_gram473_right := by decide +kernel

theorem box17503_11_gram474_run : box17503_11_gram473_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram473_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram473_left

def box17503_11_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram473_left 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram474_left : Option (Grid 11) := box17503_11_gram474_leftRows.map Grid.ofRows
theorem box17503_11_gram474_left_eq : splitChild? row17503Orientation.signs box17503_11_gram473_left 0 0 1 8 (150940375035785) false = box17503_11_gram474_left := by decide +kernel

def box17503_11_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram473_left 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram474_right : Option (Grid 11) := box17503_11_gram474_rightRows.map Grid.ofRows
theorem box17503_11_gram474_right_eq : splitChild? row17503Orientation.signs box17503_11_gram473_left 0 0 1 8 (150940375035785) true = box17503_11_gram474_right := by decide +kernel

def box17503_11_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram474_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram490_run0 : Option (Grid 11) := box17503_11_gram490_run0Rows.map Grid.ofRows
theorem box17503_11_gram490_run0_eq : (box17503_11_gram474_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram490_run0 := by decide +kernel

theorem box17503_11_gram490_run : box17503_11_gram474_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram490_run0 :=
  box17503_11_gram490_run0_eq

def box17503_11_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram490_run0 0 0 1 10 (74612961007904) false).map Grid.toRows)
def box17503_11_gram490_left : Option (Grid 11) := box17503_11_gram490_leftRows.map Grid.ofRows
theorem box17503_11_gram490_left_eq : splitChild? row17503Orientation.signs box17503_11_gram490_run0 0 0 1 10 (74612961007904) false = box17503_11_gram490_left := by decide +kernel

def box17503_11_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram490_run0 0 0 1 10 (74612961007904) true).map Grid.toRows)
def box17503_11_gram490_right : Option (Grid 11) := box17503_11_gram490_rightRows.map Grid.ofRows
theorem box17503_11_gram490_right_eq : splitChild? row17503Orientation.signs box17503_11_gram490_run0 0 0 1 10 (74612961007904) true = box17503_11_gram490_right := by decide +kernel

def box17503_11_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram490_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_11_gram514_run0 : Option (Grid 11) := box17503_11_gram514_run0Rows.map Grid.ofRows
theorem box17503_11_gram514_run0_eq : (box17503_11_gram490_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram514_run0 := by decide +kernel

theorem box17503_11_gram514_run : box17503_11_gram490_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram514_run0 :=
  box17503_11_gram514_run0_eq

def box17503_11_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram514_left : Option (Grid 11) := box17503_11_gram514_leftRows.map Grid.ofRows
theorem box17503_11_gram514_left_eq : splitChild? row17503Orientation.signs box17503_11_gram514_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram514_left := by decide +kernel

def box17503_11_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram514_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram514_right : Option (Grid 11) := box17503_11_gram514_rightRows.map Grid.ofRows
theorem box17503_11_gram514_right_eq : splitChild? row17503Orientation.signs box17503_11_gram514_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram514_right := by decide +kernel

def box17503_11_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_11_gram594_run0 : Option (Grid 11) := box17503_11_gram594_run0Rows.map Grid.ofRows
theorem box17503_11_gram594_run0_eq : (box17503_11_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_11_gram594_run0 := by decide +kernel

theorem box17503_11_gram594_run : box17503_11_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_11_gram594_run0 :=
  box17503_11_gram594_run0_eq

def box17503_11_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram594_run0 0 0 8 10 (-99565591750783) false).map Grid.toRows)
def box17503_11_gram594_left : Option (Grid 11) := box17503_11_gram594_leftRows.map Grid.ofRows
theorem box17503_11_gram594_left_eq : splitChild? row17503Orientation.signs box17503_11_gram594_run0 0 0 8 10 (-99565591750783) false = box17503_11_gram594_left := by decide +kernel

def box17503_11_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram594_run0 0 0 8 10 (-99565591750783) true).map Grid.toRows)
def box17503_11_gram594_right : Option (Grid 11) := box17503_11_gram594_rightRows.map Grid.ofRows
theorem box17503_11_gram594_right_eq : splitChild? row17503Orientation.signs box17503_11_gram594_run0 0 0 8 10 (-99565591750783) true = box17503_11_gram594_right := by decide +kernel

def box17503_11_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram594_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_11_gram595_run0 : Option (Grid 11) := box17503_11_gram595_run0Rows.map Grid.ofRows
theorem box17503_11_gram595_run0_eq : (box17503_11_gram594_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram595_run0 := by decide +kernel

theorem box17503_11_gram595_run : box17503_11_gram594_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_11_gram595_run0 :=
  box17503_11_gram595_run0_eq

def box17503_11_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram595_run0 0 0 1 8 (102504635349274) false).map Grid.toRows)
def box17503_11_gram595_left : Option (Grid 11) := box17503_11_gram595_leftRows.map Grid.ofRows
theorem box17503_11_gram595_left_eq : splitChild? row17503Orientation.signs box17503_11_gram595_run0 0 0 1 8 (102504635349274) false = box17503_11_gram595_left := by decide +kernel

def box17503_11_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram595_run0 0 0 1 8 (102504635349274) true).map Grid.toRows)
def box17503_11_gram595_right : Option (Grid 11) := box17503_11_gram595_rightRows.map Grid.ofRows
theorem box17503_11_gram595_right_eq : splitChild? row17503Orientation.signs box17503_11_gram595_run0 0 0 1 8 (102504635349274) true = box17503_11_gram595_right := by decide +kernel

def box17503_11_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram595_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_11_gram596_run0 : Option (Grid 11) := box17503_11_gram596_run0Rows.map Grid.ofRows
theorem box17503_11_gram596_run0_eq : (box17503_11_gram595_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_11_gram596_run0 := by decide +kernel

theorem box17503_11_gram596_run : box17503_11_gram595_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_11_gram596_run0 :=
  box17503_11_gram596_run0_eq

def box17503_11_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram596_run0 0 0 1 10 (149470853236539) false).map Grid.toRows)
def box17503_11_gram596_left : Option (Grid 11) := box17503_11_gram596_leftRows.map Grid.ofRows
theorem box17503_11_gram596_left_eq : splitChild? row17503Orientation.signs box17503_11_gram596_run0 0 0 1 10 (149470853236539) false = box17503_11_gram596_left := by decide +kernel

def box17503_11_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram596_run0 0 0 1 10 (149470853236539) true).map Grid.toRows)
def box17503_11_gram596_right : Option (Grid 11) := box17503_11_gram596_rightRows.map Grid.ofRows
theorem box17503_11_gram596_right_eq : splitChild? row17503Orientation.signs box17503_11_gram596_run0 0 0 1 10 (149470853236539) true = box17503_11_gram596_right := by decide +kernel

theorem box17503_11_gram597_run : box17503_11_gram596_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram596_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram596_left

def box17503_11_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram596_left 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram597_left : Option (Grid 11) := box17503_11_gram597_leftRows.map Grid.ofRows
theorem box17503_11_gram597_left_eq : splitChild? row17503Orientation.signs box17503_11_gram596_left 0 0 8 10 (-149470853236540) false = box17503_11_gram597_left := by decide +kernel

def box17503_11_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram596_left 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram597_right : Option (Grid 11) := box17503_11_gram597_rightRows.map Grid.ofRows
theorem box17503_11_gram597_right_eq : splitChild? row17503Orientation.signs box17503_11_gram596_left 0 0 8 10 (-149470853236540) true = box17503_11_gram597_right := by decide +kernel

def box17503_11_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram596_right.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
def box17503_11_gram678_run0 : Option (Grid 11) := box17503_11_gram678_run0Rows.map Grid.ofRows
theorem box17503_11_gram678_run0_eq : (box17503_11_gram596_right.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_11_gram678_run0 := by decide +kernel

theorem box17503_11_gram678_run : box17503_11_gram596_right.bind (run row17503Orientation.signs 2 0xa341a041) = box17503_11_gram678_run0 :=
  box17503_11_gram678_run0_eq

def box17503_11_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram678_run0 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram678_left : Option (Grid 11) := box17503_11_gram678_leftRows.map Grid.ofRows
theorem box17503_11_gram678_left_eq : splitChild? row17503Orientation.signs box17503_11_gram678_run0 0 0 8 10 (-149470853236540) false = box17503_11_gram678_left := by decide +kernel

def box17503_11_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram678_run0 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram678_right : Option (Grid 11) := box17503_11_gram678_rightRows.map Grid.ofRows
theorem box17503_11_gram678_right_eq : splitChild? row17503Orientation.signs box17503_11_gram678_run0 0 0 8 10 (-149470853236540) true = box17503_11_gram678_right := by decide +kernel

theorem box17503_11_gram698_run : box17503_11_gram678_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram678_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram678_right

def box17503_11_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram678_right 0 0 1 8 (54068895662763) false).map Grid.toRows)
def box17503_11_gram698_left : Option (Grid 11) := box17503_11_gram698_leftRows.map Grid.ofRows
theorem box17503_11_gram698_left_eq : splitChild? row17503Orientation.signs box17503_11_gram678_right 0 0 1 8 (54068895662763) false = box17503_11_gram698_left := by decide +kernel

def box17503_11_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram678_right 0 0 1 8 (54068895662763) true).map Grid.toRows)
def box17503_11_gram698_right : Option (Grid 11) := box17503_11_gram698_rightRows.map Grid.ofRows
theorem box17503_11_gram698_right_eq : splitChild? row17503Orientation.signs box17503_11_gram678_right 0 0 1 8 (54068895662763) true = box17503_11_gram698_right := by decide +kernel

theorem box17503_11_gram710_run : box17503_11_gram698_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram698_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram698_right

def box17503_11_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram698_right 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram710_left : Option (Grid 11) := box17503_11_gram710_leftRows.map Grid.ofRows
theorem box17503_11_gram710_left_eq : splitChild? row17503Orientation.signs box17503_11_gram698_right 0 0 1 10 (174423483979417) false = box17503_11_gram710_left := by decide +kernel

def box17503_11_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram698_right 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram710_right : Option (Grid 11) := box17503_11_gram710_rightRows.map Grid.ofRows
theorem box17503_11_gram710_right_eq : splitChild? row17503Orientation.signs box17503_11_gram698_right 0 0 1 10 (174423483979417) true = box17503_11_gram710_right := by decide +kernel

theorem box17503_11_gram757_run : box17503_11_gram595_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram595_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram595_right

def box17503_11_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram595_right 0 0 1 10 (149470853236539) false).map Grid.toRows)
def box17503_11_gram757_left : Option (Grid 11) := box17503_11_gram757_leftRows.map Grid.ofRows
theorem box17503_11_gram757_left_eq : splitChild? row17503Orientation.signs box17503_11_gram595_right 0 0 1 10 (149470853236539) false = box17503_11_gram757_left := by decide +kernel

def box17503_11_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram595_right 0 0 1 10 (149470853236539) true).map Grid.toRows)
def box17503_11_gram757_right : Option (Grid 11) := box17503_11_gram757_rightRows.map Grid.ofRows
theorem box17503_11_gram757_right_eq : splitChild? row17503Orientation.signs box17503_11_gram595_right 0 0 1 10 (149470853236539) true = box17503_11_gram757_right := by decide +kernel

theorem box17503_11_gram758_run : box17503_11_gram757_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram757_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram757_left

def box17503_11_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram757_left 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram758_left : Option (Grid 11) := box17503_11_gram758_leftRows.map Grid.ofRows
theorem box17503_11_gram758_left_eq : splitChild? row17503Orientation.signs box17503_11_gram757_left 0 0 8 10 (-149470853236540) false = box17503_11_gram758_left := by decide +kernel

def box17503_11_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram757_left 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram758_right : Option (Grid 11) := box17503_11_gram758_rightRows.map Grid.ofRows
theorem box17503_11_gram758_right_eq : splitChild? row17503Orientation.signs box17503_11_gram757_left 0 0 8 10 (-149470853236540) true = box17503_11_gram758_right := by decide +kernel

def box17503_11_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram758_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_11_gram759_run0 : Option (Grid 11) := box17503_11_gram759_run0Rows.map Grid.ofRows
theorem box17503_11_gram759_run0_eq : (box17503_11_gram758_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285)) = box17503_11_gram759_run0 := by decide +kernel

theorem box17503_11_gram759_run : box17503_11_gram758_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a285) = box17503_11_gram759_run0 :=
  box17503_11_gram759_run0_eq

def box17503_11_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram759_run0 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram759_left : Option (Grid 11) := box17503_11_gram759_leftRows.map Grid.ofRows
theorem box17503_11_gram759_left_eq : splitChild? row17503Orientation.signs box17503_11_gram759_run0 0 0 1 8 (150940375035785) false = box17503_11_gram759_left := by decide +kernel

def box17503_11_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram759_run0 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram759_right : Option (Grid 11) := box17503_11_gram759_rightRows.map Grid.ofRows
theorem box17503_11_gram759_right_eq : splitChild? row17503Orientation.signs box17503_11_gram759_run0 0 0 1 8 (150940375035785) true = box17503_11_gram759_right := by decide +kernel

theorem box17503_11_gram760_run : box17503_11_gram759_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram759_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram759_left

def box17503_11_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram759_left 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram760_left : Option (Grid 11) := box17503_11_gram760_leftRows.map Grid.ofRows
theorem box17503_11_gram760_left_eq : splitChild? row17503Orientation.signs box17503_11_gram759_left 0 0 1 10 (124518222493661) false = box17503_11_gram760_left := by decide +kernel

def box17503_11_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram759_left 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram760_right : Option (Grid 11) := box17503_11_gram760_rightRows.map Grid.ofRows
theorem box17503_11_gram760_right_eq : splitChild? row17503Orientation.signs box17503_11_gram759_left 0 0 1 10 (124518222493661) true = box17503_11_gram760_right := by decide +kernel

theorem box17503_11_gram814_run : box17503_11_gram758_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram758_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram758_right

def box17503_11_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram758_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram814_left : Option (Grid 11) := box17503_11_gram814_leftRows.map Grid.ofRows
theorem box17503_11_gram814_left_eq : splitChild? row17503Orientation.signs box17503_11_gram758_right 0 0 1 8 (150940375035785) false = box17503_11_gram814_left := by decide +kernel

def box17503_11_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram758_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram814_right : Option (Grid 11) := box17503_11_gram814_rightRows.map Grid.ofRows
theorem box17503_11_gram814_right_eq : splitChild? row17503Orientation.signs box17503_11_gram758_right 0 0 1 8 (150940375035785) true = box17503_11_gram814_right := by decide +kernel

theorem box17503_11_gram815_run : box17503_11_gram814_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram814_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram814_left

def box17503_11_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram814_left 0 0 8 10 (-124518222493662) false).map Grid.toRows)
def box17503_11_gram815_left : Option (Grid 11) := box17503_11_gram815_leftRows.map Grid.ofRows
theorem box17503_11_gram815_left_eq : splitChild? row17503Orientation.signs box17503_11_gram814_left 0 0 8 10 (-124518222493662) false = box17503_11_gram815_left := by decide +kernel

def box17503_11_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram814_left 0 0 8 10 (-124518222493662) true).map Grid.toRows)
def box17503_11_gram815_right : Option (Grid 11) := box17503_11_gram815_rightRows.map Grid.ofRows
theorem box17503_11_gram815_right_eq : splitChild? row17503Orientation.signs box17503_11_gram814_left 0 0 8 10 (-124518222493662) true = box17503_11_gram815_right := by decide +kernel

def box17503_11_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram815_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_11_gram816_run0 : Option (Grid 11) := box17503_11_gram816_run0Rows.map Grid.ofRows
theorem box17503_11_gram816_run0_eq : (box17503_11_gram815_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram816_run0 := by decide +kernel

theorem box17503_11_gram816_run : box17503_11_gram815_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_11_gram816_run0 :=
  box17503_11_gram816_run0_eq

def box17503_11_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram816_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram816_left : Option (Grid 11) := box17503_11_gram816_leftRows.map Grid.ofRows
theorem box17503_11_gram816_left_eq : splitChild? row17503Orientation.signs box17503_11_gram816_run0 0 0 1 10 (124518222493661) false = box17503_11_gram816_left := by decide +kernel

def box17503_11_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram816_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram816_right : Option (Grid 11) := box17503_11_gram816_rightRows.map Grid.ofRows
theorem box17503_11_gram816_right_eq : splitChild? row17503Orientation.signs box17503_11_gram816_run0 0 0 1 10 (124518222493661) true = box17503_11_gram816_right := by decide +kernel

theorem box17503_11_gram871_run : box17503_11_gram815_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram815_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram815_right

def box17503_11_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram815_right 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram871_left : Option (Grid 11) := box17503_11_gram871_leftRows.map Grid.ofRows
theorem box17503_11_gram871_left_eq : splitChild? row17503Orientation.signs box17503_11_gram815_right 0 0 1 10 (124518222493661) false = box17503_11_gram871_left := by decide +kernel

def box17503_11_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram815_right 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram871_right : Option (Grid 11) := box17503_11_gram871_rightRows.map Grid.ofRows
theorem box17503_11_gram871_right_eq : splitChild? row17503Orientation.signs box17503_11_gram815_right 0 0 1 10 (124518222493661) true = box17503_11_gram871_right := by decide +kernel

def box17503_11_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram814_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram922_run0 : Option (Grid 11) := box17503_11_gram922_run0Rows.map Grid.ofRows
theorem box17503_11_gram922_run0_eq : (box17503_11_gram814_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram922_run0 := by decide +kernel

theorem box17503_11_gram922_run : box17503_11_gram814_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram922_run0 :=
  box17503_11_gram922_run0_eq

def box17503_11_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram922_run0 0 0 8 10 (-124518222493662) false).map Grid.toRows)
def box17503_11_gram922_left : Option (Grid 11) := box17503_11_gram922_leftRows.map Grid.ofRows
theorem box17503_11_gram922_left_eq : splitChild? row17503Orientation.signs box17503_11_gram922_run0 0 0 8 10 (-124518222493662) false = box17503_11_gram922_left := by decide +kernel

def box17503_11_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram922_run0 0 0 8 10 (-124518222493662) true).map Grid.toRows)
def box17503_11_gram922_right : Option (Grid 11) := box17503_11_gram922_rightRows.map Grid.ofRows
theorem box17503_11_gram922_right_eq : splitChild? row17503Orientation.signs box17503_11_gram922_run0 0 0 8 10 (-124518222493662) true = box17503_11_gram922_right := by decide +kernel

theorem box17503_11_gram956_run : box17503_11_gram922_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram922_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram922_right

def box17503_11_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram922_right 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram956_left : Option (Grid 11) := box17503_11_gram956_leftRows.map Grid.ofRows
theorem box17503_11_gram956_left_eq : splitChild? row17503Orientation.signs box17503_11_gram922_right 0 0 1 10 (124518222493661) false = box17503_11_gram956_left := by decide +kernel

def box17503_11_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram922_right 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram956_right : Option (Grid 11) := box17503_11_gram956_rightRows.map Grid.ofRows
theorem box17503_11_gram956_right_eq : splitChild? row17503Orientation.signs box17503_11_gram922_right 0 0 1 10 (124518222493661) true = box17503_11_gram956_right := by decide +kernel

theorem box17503_11_gram957_run : box17503_11_gram956_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram956_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram956_left

def box17503_11_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram956_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram957_left : Option (Grid 11) := box17503_11_gram957_leftRows.map Grid.ofRows
theorem box17503_11_gram957_left_eq : splitChild? row17503Orientation.signs box17503_11_gram956_left 0 0 1 8 (175158244879040) false = box17503_11_gram957_left := by decide +kernel

def box17503_11_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram956_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram957_right : Option (Grid 11) := box17503_11_gram957_rightRows.map Grid.ofRows
theorem box17503_11_gram957_right_eq : splitChild? row17503Orientation.signs box17503_11_gram956_left 0 0 1 8 (175158244879040) true = box17503_11_gram957_right := by decide +kernel

theorem box17503_11_gram958_run : box17503_11_gram957_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram957_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram957_left

def box17503_11_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram957_left 0 0 8 10 (-112041907122223) false).map Grid.toRows)
def box17503_11_gram958_left : Option (Grid 11) := box17503_11_gram958_leftRows.map Grid.ofRows
theorem box17503_11_gram958_left_eq : splitChild? row17503Orientation.signs box17503_11_gram957_left 0 0 8 10 (-112041907122223) false = box17503_11_gram958_left := by decide +kernel

def box17503_11_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram957_left 0 0 8 10 (-112041907122223) true).map Grid.toRows)
def box17503_11_gram958_right : Option (Grid 11) := box17503_11_gram958_rightRows.map Grid.ofRows
theorem box17503_11_gram958_right_eq : splitChild? row17503Orientation.signs box17503_11_gram957_left 0 0 8 10 (-112041907122223) true = box17503_11_gram958_right := by decide +kernel

def box17503_11_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram957_right.bind (run row17503Orientation.signs 4 0x9031938191a88431))).map Grid.toRows)
def box17503_11_gram991_run0 : Option (Grid 11) := box17503_11_gram991_run0Rows.map Grid.ofRows
theorem box17503_11_gram991_run0_eq : (box17503_11_gram957_right.bind (run row17503Orientation.signs 4 0x9031938191a88431)) = box17503_11_gram991_run0 := by decide +kernel

theorem box17503_11_gram991_run : box17503_11_gram957_right.bind (run row17503Orientation.signs 4 0x9031938191a88431) = box17503_11_gram991_run0 :=
  box17503_11_gram991_run0_eq

def box17503_11_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram991_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
def box17503_11_gram991_left : Option (Grid 11) := box17503_11_gram991_leftRows.map Grid.ofRows
theorem box17503_11_gram991_left_eq : splitChild? row17503Orientation.signs box17503_11_gram991_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram991_left := by decide +kernel

def box17503_11_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram991_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
def box17503_11_gram991_right : Option (Grid 11) := box17503_11_gram991_rightRows.map Grid.ofRows
theorem box17503_11_gram991_right_eq : splitChild? row17503Orientation.signs box17503_11_gram991_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram991_right := by decide +kernel

def box17503_11_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram757_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_11_gram1051_run0 : Option (Grid 11) := box17503_11_gram1051_run0Rows.map Grid.ofRows
theorem box17503_11_gram1051_run0_eq : (box17503_11_gram757_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1051_run0 := by decide +kernel

theorem box17503_11_gram1051_run : box17503_11_gram757_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1051_run0 :=
  box17503_11_gram1051_run0_eq

def box17503_11_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1051_run0 0 0 8 10 (-149470853236540) false).map Grid.toRows)
def box17503_11_gram1051_left : Option (Grid 11) := box17503_11_gram1051_leftRows.map Grid.ofRows
theorem box17503_11_gram1051_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1051_run0 0 0 8 10 (-149470853236540) false = box17503_11_gram1051_left := by decide +kernel

def box17503_11_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1051_run0 0 0 8 10 (-149470853236540) true).map Grid.toRows)
def box17503_11_gram1051_right : Option (Grid 11) := box17503_11_gram1051_rightRows.map Grid.ofRows
theorem box17503_11_gram1051_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1051_run0 0 0 8 10 (-149470853236540) true = box17503_11_gram1051_right := by decide +kernel

theorem box17503_11_gram1053_run : box17503_11_gram1051_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1051_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1051_right

def box17503_11_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1051_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram1053_left : Option (Grid 11) := box17503_11_gram1053_leftRows.map Grid.ofRows
theorem box17503_11_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1051_right 0 0 1 8 (150940375035785) false = box17503_11_gram1053_left := by decide +kernel

def box17503_11_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1051_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram1053_right : Option (Grid 11) := box17503_11_gram1053_rightRows.map Grid.ofRows
theorem box17503_11_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1051_right 0 0 1 8 (150940375035785) true = box17503_11_gram1053_right := by decide +kernel

theorem box17503_11_gram1054_run : box17503_11_gram1053_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1053_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1053_left

def box17503_11_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1053_left 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram1054_left : Option (Grid 11) := box17503_11_gram1054_leftRows.map Grid.ofRows
theorem box17503_11_gram1054_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1053_left 0 0 1 10 (174423483979417) false = box17503_11_gram1054_left := by decide +kernel

def box17503_11_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1053_left 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram1054_right : Option (Grid 11) := box17503_11_gram1054_rightRows.map Grid.ofRows
theorem box17503_11_gram1054_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1053_left 0 0 1 10 (174423483979417) true = box17503_11_gram1054_right := by decide +kernel

theorem box17503_11_gram1055_run : box17503_11_gram1054_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1054_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1054_left

def box17503_11_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1054_left 0 0 8 10 (-124518222493662) false).map Grid.toRows)
def box17503_11_gram1055_left : Option (Grid 11) := box17503_11_gram1055_leftRows.map Grid.ofRows
theorem box17503_11_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1054_left 0 0 8 10 (-124518222493662) false = box17503_11_gram1055_left := by decide +kernel

def box17503_11_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1054_left 0 0 8 10 (-124518222493662) true).map Grid.toRows)
def box17503_11_gram1055_right : Option (Grid 11) := box17503_11_gram1055_rightRows.map Grid.ofRows
theorem box17503_11_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1054_left 0 0 8 10 (-124518222493662) true = box17503_11_gram1055_right := by decide +kernel

theorem box17503_11_gram1108_run : box17503_11_gram594_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram594_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram594_right

def box17503_11_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram594_right 0 0 1 8 (102504635349274) false).map Grid.toRows)
def box17503_11_gram1108_left : Option (Grid 11) := box17503_11_gram1108_leftRows.map Grid.ofRows
theorem box17503_11_gram1108_left_eq : splitChild? row17503Orientation.signs box17503_11_gram594_right 0 0 1 8 (102504635349274) false = box17503_11_gram1108_left := by decide +kernel

def box17503_11_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram594_right 0 0 1 8 (102504635349274) true).map Grid.toRows)
def box17503_11_gram1108_right : Option (Grid 11) := box17503_11_gram1108_rightRows.map Grid.ofRows
theorem box17503_11_gram1108_right_eq : splitChild? row17503Orientation.signs box17503_11_gram594_right 0 0 1 8 (102504635349274) true = box17503_11_gram1108_right := by decide +kernel

def box17503_11_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1108_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_11_gram1109_run0 : Option (Grid 11) := box17503_11_gram1109_run0Rows.map Grid.ofRows
theorem box17503_11_gram1109_run0_eq : (box17503_11_gram1108_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_11_gram1109_run0 := by decide +kernel

theorem box17503_11_gram1109_run : box17503_11_gram1108_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_11_gram1109_run0 :=
  box17503_11_gram1109_run0_eq

def box17503_11_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1109_run0 0 0 1 10 (149470853236539) false).map Grid.toRows)
def box17503_11_gram1109_left : Option (Grid 11) := box17503_11_gram1109_leftRows.map Grid.ofRows
theorem box17503_11_gram1109_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1109_run0 0 0 1 10 (149470853236539) false = box17503_11_gram1109_left := by decide +kernel

def box17503_11_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1109_run0 0 0 1 10 (149470853236539) true).map Grid.toRows)
def box17503_11_gram1109_right : Option (Grid 11) := box17503_11_gram1109_rightRows.map Grid.ofRows
theorem box17503_11_gram1109_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1109_run0 0 0 1 10 (149470853236539) true = box17503_11_gram1109_right := by decide +kernel

theorem box17503_11_gram1168_run : box17503_11_gram1108_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1108_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1108_right

def box17503_11_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1108_right 0 0 1 10 (149470853236539) false).map Grid.toRows)
def box17503_11_gram1168_left : Option (Grid 11) := box17503_11_gram1168_leftRows.map Grid.ofRows
theorem box17503_11_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1108_right 0 0 1 10 (149470853236539) false = box17503_11_gram1168_left := by decide +kernel

def box17503_11_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1108_right 0 0 1 10 (149470853236539) true).map Grid.toRows)
def box17503_11_gram1168_right : Option (Grid 11) := box17503_11_gram1168_rightRows.map Grid.ofRows
theorem box17503_11_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1108_right 0 0 1 10 (149470853236539) true = box17503_11_gram1168_right := by decide +kernel

theorem box17503_11_gram1169_run : box17503_11_gram1168_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1168_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1168_left

def box17503_11_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1168_left 0 0 8 10 (-49660330265027) false).map Grid.toRows)
def box17503_11_gram1169_left : Option (Grid 11) := box17503_11_gram1169_leftRows.map Grid.ofRows
theorem box17503_11_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1168_left 0 0 8 10 (-49660330265027) false = box17503_11_gram1169_left := by decide +kernel

def box17503_11_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1168_left 0 0 8 10 (-49660330265027) true).map Grid.toRows)
def box17503_11_gram1169_right : Option (Grid 11) := box17503_11_gram1169_rightRows.map Grid.ofRows
theorem box17503_11_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1168_left 0 0 8 10 (-49660330265027) true = box17503_11_gram1169_right := by decide +kernel

theorem box17503_11_gram1170_run : box17503_11_gram1169_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1169_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1169_left

def box17503_11_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1169_left 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram1170_left : Option (Grid 11) := box17503_11_gram1170_leftRows.map Grid.ofRows
theorem box17503_11_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1169_left 0 0 1 8 (150940375035785) false = box17503_11_gram1170_left := by decide +kernel

def box17503_11_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1169_left 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram1170_right : Option (Grid 11) := box17503_11_gram1170_rightRows.map Grid.ofRows
theorem box17503_11_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1169_left 0 0 1 8 (150940375035785) true = box17503_11_gram1170_right := by decide +kernel

def box17503_11_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1170_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_11_gram1171_run0 : Option (Grid 11) := box17503_11_gram1171_run0Rows.map Grid.ofRows
theorem box17503_11_gram1171_run0_eq : (box17503_11_gram1170_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1171_run0 := by decide +kernel

theorem box17503_11_gram1171_run : box17503_11_gram1170_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1171_run0 :=
  box17503_11_gram1171_run0_eq

def box17503_11_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1171_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram1171_left : Option (Grid 11) := box17503_11_gram1171_leftRows.map Grid.ofRows
theorem box17503_11_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1171_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1171_left := by decide +kernel

def box17503_11_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1171_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram1171_right : Option (Grid 11) := box17503_11_gram1171_rightRows.map Grid.ofRows
theorem box17503_11_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1171_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1171_right := by decide +kernel

def box17503_11_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1170_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram1232_run0 : Option (Grid 11) := box17503_11_gram1232_run0Rows.map Grid.ofRows
theorem box17503_11_gram1232_run0_eq : (box17503_11_gram1170_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1232_run0 := by decide +kernel

theorem box17503_11_gram1232_run : box17503_11_gram1170_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1232_run0 :=
  box17503_11_gram1232_run0_eq

def box17503_11_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1232_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram1232_left : Option (Grid 11) := box17503_11_gram1232_leftRows.map Grid.ofRows
theorem box17503_11_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1232_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1232_left := by decide +kernel

def box17503_11_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1232_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram1232_right : Option (Grid 11) := box17503_11_gram1232_rightRows.map Grid.ofRows
theorem box17503_11_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1232_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1232_right := by decide +kernel

theorem box17503_11_gram1233_run : box17503_11_gram1232_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1232_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1232_left

def box17503_11_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1232_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram1233_left : Option (Grid 11) := box17503_11_gram1233_leftRows.map Grid.ofRows
theorem box17503_11_gram1233_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1232_left 0 0 8 10 (-74612961007905) false = box17503_11_gram1233_left := by decide +kernel

def box17503_11_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1232_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram1233_right : Option (Grid 11) := box17503_11_gram1233_rightRows.map Grid.ofRows
theorem box17503_11_gram1233_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1232_left 0 0 8 10 (-74612961007905) true = box17503_11_gram1233_right := by decide +kernel

theorem box17503_11_gram1234_run : box17503_11_gram1233_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1233_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1233_left

def box17503_11_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1233_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1234_left : Option (Grid 11) := box17503_11_gram1234_leftRows.map Grid.ofRows
theorem box17503_11_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1233_left 0 0 1 8 (175158244879040) false = box17503_11_gram1234_left := by decide +kernel

def box17503_11_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1233_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1234_right : Option (Grid 11) := box17503_11_gram1234_rightRows.map Grid.ofRows
theorem box17503_11_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1233_left 0 0 1 8 (175158244879040) true = box17503_11_gram1234_right := by decide +kernel

def box17503_11_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1234_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram1256_run0 : Option (Grid 11) := box17503_11_gram1256_run0Rows.map Grid.ofRows
theorem box17503_11_gram1256_run0_eq : (box17503_11_gram1234_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1256_run0 := by decide +kernel

theorem box17503_11_gram1256_run : box17503_11_gram1234_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1256_run0 :=
  box17503_11_gram1256_run0_eq

def box17503_11_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1256_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
def box17503_11_gram1256_left : Option (Grid 11) := box17503_11_gram1256_leftRows.map Grid.ofRows
theorem box17503_11_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1256_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1256_left := by decide +kernel

def box17503_11_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1256_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
def box17503_11_gram1256_right : Option (Grid 11) := box17503_11_gram1256_rightRows.map Grid.ofRows
theorem box17503_11_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1256_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1256_right := by decide +kernel

def box17503_11_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1256_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
def box17503_11_gram1280_run0 : Option (Grid 11) := box17503_11_gram1280_run0Rows.map Grid.ofRows
theorem box17503_11_gram1280_run0_eq : (box17503_11_gram1256_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_11_gram1280_run0 := by decide +kernel

theorem box17503_11_gram1280_run : box17503_11_gram1256_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_11_gram1280_run0 :=
  box17503_11_gram1280_run0_eq

def box17503_11_gram1280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1280_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
def box17503_11_gram1280_left : Option (Grid 11) := box17503_11_gram1280_leftRows.map Grid.ofRows
theorem box17503_11_gram1280_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1280_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1280_left := by decide +kernel

def box17503_11_gram1280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1280_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
def box17503_11_gram1280_right : Option (Grid 11) := box17503_11_gram1280_rightRows.map Grid.ofRows
theorem box17503_11_gram1280_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1280_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1280_right := by decide +kernel

theorem box17503_11_gram1307_run : box17503_11_gram1233_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1233_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1233_right

def box17503_11_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1233_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1307_left : Option (Grid 11) := box17503_11_gram1307_leftRows.map Grid.ofRows
theorem box17503_11_gram1307_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1233_right 0 0 1 8 (175158244879040) false = box17503_11_gram1307_left := by decide +kernel

def box17503_11_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1233_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1307_right : Option (Grid 11) := box17503_11_gram1307_rightRows.map Grid.ofRows
theorem box17503_11_gram1307_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1233_right 0 0 1 8 (175158244879040) true = box17503_11_gram1307_right := by decide +kernel

def box17503_11_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1307_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram1321_run0 : Option (Grid 11) := box17503_11_gram1321_run0Rows.map Grid.ofRows
theorem box17503_11_gram1321_run0_eq : (box17503_11_gram1307_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1321_run0 := by decide +kernel

theorem box17503_11_gram1321_run : box17503_11_gram1307_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1321_run0 :=
  box17503_11_gram1321_run0_eq

def box17503_11_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1321_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
def box17503_11_gram1321_left : Option (Grid 11) := box17503_11_gram1321_leftRows.map Grid.ofRows
theorem box17503_11_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1321_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1321_left := by decide +kernel

def box17503_11_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1321_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
def box17503_11_gram1321_right : Option (Grid 11) := box17503_11_gram1321_rightRows.map Grid.ofRows
theorem box17503_11_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1321_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1321_right := by decide +kernel

def box17503_11_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1232_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_11_gram1356_run0 : Option (Grid 11) := box17503_11_gram1356_run0Rows.map Grid.ofRows
theorem box17503_11_gram1356_run0_eq : (box17503_11_gram1232_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1356_run0 := by decide +kernel

theorem box17503_11_gram1356_run : box17503_11_gram1232_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1356_run0 :=
  box17503_11_gram1356_run0_eq

def box17503_11_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram1356_left : Option (Grid 11) := box17503_11_gram1356_leftRows.map Grid.ofRows
theorem box17503_11_gram1356_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram1356_left := by decide +kernel

def box17503_11_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram1356_right : Option (Grid 11) := box17503_11_gram1356_rightRows.map Grid.ofRows
theorem box17503_11_gram1356_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram1356_right := by decide +kernel

theorem box17503_11_gram1357_run : box17503_11_gram1356_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1356_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1356_left

def box17503_11_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1357_left : Option (Grid 11) := box17503_11_gram1357_leftRows.map Grid.ofRows
theorem box17503_11_gram1357_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_left 0 0 1 8 (175158244879040) false = box17503_11_gram1357_left := by decide +kernel

def box17503_11_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1357_right : Option (Grid 11) := box17503_11_gram1357_rightRows.map Grid.ofRows
theorem box17503_11_gram1357_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_left 0 0 1 8 (175158244879040) true = box17503_11_gram1357_right := by decide +kernel

theorem box17503_11_gram1358_run : box17503_11_gram1357_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1357_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1357_left

def box17503_11_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1357_left 0 0 1 10 (136994537865100) false).map Grid.toRows)
def box17503_11_gram1358_left : Option (Grid 11) := box17503_11_gram1358_leftRows.map Grid.ofRows
theorem box17503_11_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1357_left 0 0 1 10 (136994537865100) false = box17503_11_gram1358_left := by decide +kernel

def box17503_11_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1357_left 0 0 1 10 (136994537865100) true).map Grid.toRows)
def box17503_11_gram1358_right : Option (Grid 11) := box17503_11_gram1358_rightRows.map Grid.ofRows
theorem box17503_11_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1357_left 0 0 1 10 (136994537865100) true = box17503_11_gram1358_right := by decide +kernel

def box17503_11_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1357_right.bind (run row17503Orientation.signs 6 0x51989381a31091a8a0818431))).map Grid.toRows)
def box17503_11_gram1393_run0 : Option (Grid 11) := box17503_11_gram1393_run0Rows.map Grid.ofRows
theorem box17503_11_gram1393_run0_eq : (box17503_11_gram1357_right.bind (run row17503Orientation.signs 6 0x51989381a31091a8a0818431)) = box17503_11_gram1393_run0 := by decide +kernel

theorem box17503_11_gram1393_run : box17503_11_gram1357_right.bind (run row17503Orientation.signs 6 0x51989381a31091a8a0818431) = box17503_11_gram1393_run0 :=
  box17503_11_gram1393_run0_eq

def box17503_11_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1393_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
def box17503_11_gram1393_left : Option (Grid 11) := box17503_11_gram1393_leftRows.map Grid.ofRows
theorem box17503_11_gram1393_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1393_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1393_left := by decide +kernel

def box17503_11_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1393_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
def box17503_11_gram1393_right : Option (Grid 11) := box17503_11_gram1393_rightRows.map Grid.ofRows
theorem box17503_11_gram1393_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1393_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1393_right := by decide +kernel

theorem box17503_11_gram1422_run : box17503_11_gram1356_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1356_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1356_right

def box17503_11_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1422_left : Option (Grid 11) := box17503_11_gram1422_leftRows.map Grid.ofRows
theorem box17503_11_gram1422_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_right 0 0 1 8 (175158244879040) false = box17503_11_gram1422_left := by decide +kernel

def box17503_11_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1356_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1422_right : Option (Grid 11) := box17503_11_gram1422_rightRows.map Grid.ofRows
theorem box17503_11_gram1422_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1356_right 0 0 1 8 (175158244879040) true = box17503_11_gram1422_right := by decide +kernel

def box17503_11_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1422_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram1440_run0 : Option (Grid 11) := box17503_11_gram1440_run0Rows.map Grid.ofRows
theorem box17503_11_gram1440_run0_eq : (box17503_11_gram1422_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1440_run0 := by decide +kernel

theorem box17503_11_gram1440_run : box17503_11_gram1422_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1440_run0 :=
  box17503_11_gram1440_run0_eq

def box17503_11_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1440_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
def box17503_11_gram1440_left : Option (Grid 11) := box17503_11_gram1440_leftRows.map Grid.ofRows
theorem box17503_11_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1440_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1440_left := by decide +kernel

def box17503_11_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1440_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
def box17503_11_gram1440_right : Option (Grid 11) := box17503_11_gram1440_rightRows.map Grid.ofRows
theorem box17503_11_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1440_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1440_right := by decide +kernel

theorem box17503_11_gram1485_run : box17503_11_gram1169_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1169_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1169_right

def box17503_11_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1169_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram1485_left : Option (Grid 11) := box17503_11_gram1485_leftRows.map Grid.ofRows
theorem box17503_11_gram1485_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1169_right 0 0 1 8 (150940375035785) false = box17503_11_gram1485_left := by decide +kernel

def box17503_11_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1169_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram1485_right : Option (Grid 11) := box17503_11_gram1485_rightRows.map Grid.ofRows
theorem box17503_11_gram1485_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1169_right 0 0 1 8 (150940375035785) true = box17503_11_gram1485_right := by decide +kernel

theorem box17503_11_gram1523_run : box17503_11_gram1485_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1485_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1485_right

def box17503_11_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1485_right 0 0 8 10 (-24707699522149) false).map Grid.toRows)
def box17503_11_gram1523_left : Option (Grid 11) := box17503_11_gram1523_leftRows.map Grid.ofRows
theorem box17503_11_gram1523_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1485_right 0 0 8 10 (-24707699522149) false = box17503_11_gram1523_left := by decide +kernel

def box17503_11_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1485_right 0 0 8 10 (-24707699522149) true).map Grid.toRows)
def box17503_11_gram1523_right : Option (Grid 11) := box17503_11_gram1523_rightRows.map Grid.ofRows
theorem box17503_11_gram1523_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1485_right 0 0 8 10 (-24707699522149) true = box17503_11_gram1523_right := by decide +kernel

theorem box17503_11_gram1524_run : box17503_11_gram1523_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1523_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1523_left

def box17503_11_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1523_left 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram1524_left : Option (Grid 11) := box17503_11_gram1524_leftRows.map Grid.ofRows
theorem box17503_11_gram1524_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1523_left 0 0 1 10 (124518222493661) false = box17503_11_gram1524_left := by decide +kernel

def box17503_11_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1523_left 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram1524_right : Option (Grid 11) := box17503_11_gram1524_rightRows.map Grid.ofRows
theorem box17503_11_gram1524_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1523_left 0 0 1 10 (124518222493661) true = box17503_11_gram1524_right := by decide +kernel

theorem box17503_11_gram1525_run : box17503_11_gram1524_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1524_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1524_left

def box17503_11_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1524_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1525_left : Option (Grid 11) := box17503_11_gram1525_leftRows.map Grid.ofRows
theorem box17503_11_gram1525_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1524_left 0 0 1 8 (175158244879040) false = box17503_11_gram1525_left := by decide +kernel

def box17503_11_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1524_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1525_right : Option (Grid 11) := box17503_11_gram1525_rightRows.map Grid.ofRows
theorem box17503_11_gram1525_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1524_left 0 0 1 8 (175158244879040) true = box17503_11_gram1525_right := by decide +kernel

def box17503_11_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1524_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_11_gram1566_run0 : Option (Grid 11) := box17503_11_gram1566_run0Rows.map Grid.ofRows
theorem box17503_11_gram1566_run0_eq : (box17503_11_gram1524_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1566_run0 := by decide +kernel

theorem box17503_11_gram1566_run : box17503_11_gram1524_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1566_run0 :=
  box17503_11_gram1566_run0_eq

def box17503_11_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1566_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1566_left : Option (Grid 11) := box17503_11_gram1566_leftRows.map Grid.ofRows
theorem box17503_11_gram1566_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1566_run0 0 0 1 8 (175158244879040) false = box17503_11_gram1566_left := by decide +kernel

def box17503_11_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1566_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1566_right : Option (Grid 11) := box17503_11_gram1566_rightRows.map Grid.ofRows
theorem box17503_11_gram1566_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1566_run0 0 0 1 8 (175158244879040) true = box17503_11_gram1566_right := by decide +kernel

def box17503_11_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1566_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_11_gram1584_run0 : Option (Grid 11) := box17503_11_gram1584_run0Rows.map Grid.ofRows
theorem box17503_11_gram1584_run0_eq : (box17503_11_gram1566_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram1584_run0 := by decide +kernel

theorem box17503_11_gram1584_run : box17503_11_gram1566_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram1584_run0 :=
  box17503_11_gram1584_run0_eq

def box17503_11_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1584_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
def box17503_11_gram1584_left : Option (Grid 11) := box17503_11_gram1584_leftRows.map Grid.ofRows
theorem box17503_11_gram1584_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1584_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1584_left := by decide +kernel

def box17503_11_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1584_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
def box17503_11_gram1584_right : Option (Grid 11) := box17503_11_gram1584_rightRows.map Grid.ofRows
theorem box17503_11_gram1584_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1584_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1584_right := by decide +kernel

def box17503_11_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1523_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_11_gram1621_run0 : Option (Grid 11) := box17503_11_gram1621_run0Rows.map Grid.ofRows
theorem box17503_11_gram1621_run0_eq : (box17503_11_gram1523_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_11_gram1621_run0 := by decide +kernel

theorem box17503_11_gram1621_run : box17503_11_gram1523_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_11_gram1621_run0 :=
  box17503_11_gram1621_run0_eq

def box17503_11_gram1621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1621_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
def box17503_11_gram1621_left : Option (Grid 11) := box17503_11_gram1621_leftRows.map Grid.ofRows
theorem box17503_11_gram1621_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1621_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1621_left := by decide +kernel

def box17503_11_gram1621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1621_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
def box17503_11_gram1621_right : Option (Grid 11) := box17503_11_gram1621_rightRows.map Grid.ofRows
theorem box17503_11_gram1621_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1621_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1621_right := by decide +kernel

def box17503_11_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1621_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_11_gram1645_run0 : Option (Grid 11) := box17503_11_gram1645_run0Rows.map Grid.ofRows
theorem box17503_11_gram1645_run0_eq : (box17503_11_gram1621_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1645_run0 := by decide +kernel

theorem box17503_11_gram1645_run : box17503_11_gram1621_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1645_run0 :=
  box17503_11_gram1645_run0_eq

def box17503_11_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1645_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1645_left : Option (Grid 11) := box17503_11_gram1645_leftRows.map Grid.ofRows
theorem box17503_11_gram1645_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1645_run0 0 0 1 8 (175158244879040) false = box17503_11_gram1645_left := by decide +kernel

def box17503_11_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1645_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1645_right : Option (Grid 11) := box17503_11_gram1645_rightRows.map Grid.ofRows
theorem box17503_11_gram1645_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1645_run0 0 0 1 8 (175158244879040) true = box17503_11_gram1645_right := by decide +kernel

def box17503_11_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1645_right.bind (run row17503Orientation.signs 8 0x9381438184a184a5918354a151a88031))).map Grid.toRows)
def box17503_11_gram1669_run0 : Option (Grid 11) := box17503_11_gram1669_run0Rows.map Grid.ofRows
theorem box17503_11_gram1669_run0_eq : (box17503_11_gram1645_right.bind (run row17503Orientation.signs 8 0x9381438184a184a5918354a151a88031)) = box17503_11_gram1669_run0 := by decide +kernel

theorem box17503_11_gram1669_run : box17503_11_gram1645_right.bind (run row17503Orientation.signs 8 0x9381438184a184a5918354a151a88031) = box17503_11_gram1669_run0 :=
  box17503_11_gram1669_run0_eq

def box17503_11_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1669_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
def box17503_11_gram1669_left : Option (Grid 11) := box17503_11_gram1669_leftRows.map Grid.ofRows
theorem box17503_11_gram1669_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1669_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1669_left := by decide +kernel

def box17503_11_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1669_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
def box17503_11_gram1669_right : Option (Grid 11) := box17503_11_gram1669_rightRows.map Grid.ofRows
theorem box17503_11_gram1669_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1669_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1669_right := by decide +kernel

def box17503_11_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1168_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_11_gram1696_run0 : Option (Grid 11) := box17503_11_gram1696_run0Rows.map Grid.ofRows
theorem box17503_11_gram1696_run0_eq : (box17503_11_gram1168_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1696_run0 := by decide +kernel

theorem box17503_11_gram1696_run : box17503_11_gram1168_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1696_run0 :=
  box17503_11_gram1696_run0_eq

def box17503_11_gram1696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_run0 0 0 8 10 (-49660330265027) false).map Grid.toRows)
def box17503_11_gram1696_left : Option (Grid 11) := box17503_11_gram1696_leftRows.map Grid.ofRows
theorem box17503_11_gram1696_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_run0 0 0 8 10 (-49660330265027) false = box17503_11_gram1696_left := by decide +kernel

def box17503_11_gram1696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_run0 0 0 8 10 (-49660330265027) true).map Grid.toRows)
def box17503_11_gram1696_right : Option (Grid 11) := box17503_11_gram1696_rightRows.map Grid.ofRows
theorem box17503_11_gram1696_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_run0 0 0 8 10 (-49660330265027) true = box17503_11_gram1696_right := by decide +kernel

theorem box17503_11_gram1697_run : box17503_11_gram1696_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1696_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1696_left

def box17503_11_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_left 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram1697_left : Option (Grid 11) := box17503_11_gram1697_leftRows.map Grid.ofRows
theorem box17503_11_gram1697_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_left 0 0 1 8 (150940375035785) false = box17503_11_gram1697_left := by decide +kernel

def box17503_11_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_left 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram1697_right : Option (Grid 11) := box17503_11_gram1697_rightRows.map Grid.ofRows
theorem box17503_11_gram1697_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_left 0 0 1 8 (150940375035785) true = box17503_11_gram1697_right := by decide +kernel

theorem box17503_11_gram1698_run : box17503_11_gram1697_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1697_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1697_left

def box17503_11_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1697_left 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram1698_left : Option (Grid 11) := box17503_11_gram1698_leftRows.map Grid.ofRows
theorem box17503_11_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1697_left 0 0 1 10 (174423483979417) false = box17503_11_gram1698_left := by decide +kernel

def box17503_11_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1697_left 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram1698_right : Option (Grid 11) := box17503_11_gram1698_rightRows.map Grid.ofRows
theorem box17503_11_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1697_left 0 0 1 10 (174423483979417) true = box17503_11_gram1698_right := by decide +kernel

theorem box17503_11_gram1699_run : box17503_11_gram1698_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1698_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1698_left

def box17503_11_gram1699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1698_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram1699_left : Option (Grid 11) := box17503_11_gram1699_leftRows.map Grid.ofRows
theorem box17503_11_gram1699_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1698_left 0 0 8 10 (-74612961007905) false = box17503_11_gram1699_left := by decide +kernel

def box17503_11_gram1699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1698_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram1699_right : Option (Grid 11) := box17503_11_gram1699_rightRows.map Grid.ofRows
theorem box17503_11_gram1699_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1698_left 0 0 8 10 (-74612961007905) true = box17503_11_gram1699_right := by decide +kernel

def box17503_11_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1698_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_11_gram1754_run0 : Option (Grid 11) := box17503_11_gram1754_run0Rows.map Grid.ofRows
theorem box17503_11_gram1754_run0_eq : (box17503_11_gram1698_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1754_run0 := by decide +kernel

theorem box17503_11_gram1754_run : box17503_11_gram1698_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1754_run0 :=
  box17503_11_gram1754_run0_eq

def box17503_11_gram1754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1754_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram1754_left : Option (Grid 11) := box17503_11_gram1754_leftRows.map Grid.ofRows
theorem box17503_11_gram1754_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1754_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram1754_left := by decide +kernel

def box17503_11_gram1754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1754_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram1754_right : Option (Grid 11) := box17503_11_gram1754_rightRows.map Grid.ofRows
theorem box17503_11_gram1754_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1754_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram1754_right := by decide +kernel

theorem box17503_11_gram1795_run : box17503_11_gram1697_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1697_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1697_right

def box17503_11_gram1795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1697_right 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram1795_left : Option (Grid 11) := box17503_11_gram1795_leftRows.map Grid.ofRows
theorem box17503_11_gram1795_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1697_right 0 0 1 10 (174423483979417) false = box17503_11_gram1795_left := by decide +kernel

def box17503_11_gram1795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1697_right 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram1795_right : Option (Grid 11) := box17503_11_gram1795_rightRows.map Grid.ofRows
theorem box17503_11_gram1795_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1697_right 0 0 1 10 (174423483979417) true = box17503_11_gram1795_right := by decide +kernel

theorem box17503_11_gram1796_run : box17503_11_gram1795_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1795_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1795_left

def box17503_11_gram1796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1795_left 0 0 8 10 (-74612961007905) false).map Grid.toRows)
def box17503_11_gram1796_left : Option (Grid 11) := box17503_11_gram1796_leftRows.map Grid.ofRows
theorem box17503_11_gram1796_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1795_left 0 0 8 10 (-74612961007905) false = box17503_11_gram1796_left := by decide +kernel

def box17503_11_gram1796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1795_left 0 0 8 10 (-74612961007905) true).map Grid.toRows)
def box17503_11_gram1796_right : Option (Grid 11) := box17503_11_gram1796_rightRows.map Grid.ofRows
theorem box17503_11_gram1796_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1795_left 0 0 8 10 (-74612961007905) true = box17503_11_gram1796_right := by decide +kernel

theorem box17503_11_gram1812_run : box17503_11_gram1796_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1796_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1796_right

def box17503_11_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1796_right 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1812_left : Option (Grid 11) := box17503_11_gram1812_leftRows.map Grid.ofRows
theorem box17503_11_gram1812_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1796_right 0 0 1 8 (175158244879040) false = box17503_11_gram1812_left := by decide +kernel

def box17503_11_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1796_right 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1812_right : Option (Grid 11) := box17503_11_gram1812_rightRows.map Grid.ofRows
theorem box17503_11_gram1812_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1796_right 0 0 1 8 (175158244879040) true = box17503_11_gram1812_right := by decide +kernel

theorem box17503_11_gram1852_run : box17503_11_gram1696_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1696_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1696_right

def box17503_11_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_right 0 0 1 8 (150940375035785) false).map Grid.toRows)
def box17503_11_gram1852_left : Option (Grid 11) := box17503_11_gram1852_leftRows.map Grid.ofRows
theorem box17503_11_gram1852_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_right 0 0 1 8 (150940375035785) false = box17503_11_gram1852_left := by decide +kernel

def box17503_11_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1696_right 0 0 1 8 (150940375035785) true).map Grid.toRows)
def box17503_11_gram1852_right : Option (Grid 11) := box17503_11_gram1852_rightRows.map Grid.ofRows
theorem box17503_11_gram1852_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1696_right 0 0 1 8 (150940375035785) true = box17503_11_gram1852_right := by decide +kernel

def box17503_11_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1852_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_11_gram1853_run0 : Option (Grid 11) := box17503_11_gram1853_run0Rows.map Grid.ofRows
theorem box17503_11_gram1853_run0_eq : (box17503_11_gram1852_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_11_gram1853_run0 := by decide +kernel

theorem box17503_11_gram1853_run : box17503_11_gram1852_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_11_gram1853_run0 :=
  box17503_11_gram1853_run0_eq

def box17503_11_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1853_run0 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram1853_left : Option (Grid 11) := box17503_11_gram1853_leftRows.map Grid.ofRows
theorem box17503_11_gram1853_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1853_run0 0 0 1 10 (174423483979417) false = box17503_11_gram1853_left := by decide +kernel

def box17503_11_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1853_run0 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram1853_right : Option (Grid 11) := box17503_11_gram1853_rightRows.map Grid.ofRows
theorem box17503_11_gram1853_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1853_run0 0 0 1 10 (174423483979417) true = box17503_11_gram1853_right := by decide +kernel

def box17503_11_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1853_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_11_gram1893_run0 : Option (Grid 11) := box17503_11_gram1893_run0Rows.map Grid.ofRows
theorem box17503_11_gram1893_run0_eq : (box17503_11_gram1853_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1893_run0 := by decide +kernel

theorem box17503_11_gram1893_run : box17503_11_gram1853_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1893_run0 :=
  box17503_11_gram1893_run0_eq

def box17503_11_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1893_run0 0 0 8 10 (-24707699522149) false).map Grid.toRows)
def box17503_11_gram1893_left : Option (Grid 11) := box17503_11_gram1893_leftRows.map Grid.ofRows
theorem box17503_11_gram1893_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1893_run0 0 0 8 10 (-24707699522149) false = box17503_11_gram1893_left := by decide +kernel

def box17503_11_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1893_run0 0 0 8 10 (-24707699522149) true).map Grid.toRows)
def box17503_11_gram1893_right : Option (Grid 11) := box17503_11_gram1893_rightRows.map Grid.ofRows
theorem box17503_11_gram1893_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1893_run0 0 0 8 10 (-24707699522149) true = box17503_11_gram1893_right := by decide +kernel

theorem box17503_11_gram1938_run : box17503_11_gram1852_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1852_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1852_right

def box17503_11_gram1938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1852_right 0 0 1 10 (174423483979417) false).map Grid.toRows)
def box17503_11_gram1938_left : Option (Grid 11) := box17503_11_gram1938_leftRows.map Grid.ofRows
theorem box17503_11_gram1938_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1852_right 0 0 1 10 (174423483979417) false = box17503_11_gram1938_left := by decide +kernel

def box17503_11_gram1938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1852_right 0 0 1 10 (174423483979417) true).map Grid.toRows)
def box17503_11_gram1938_right : Option (Grid 11) := box17503_11_gram1938_rightRows.map Grid.ofRows
theorem box17503_11_gram1938_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1852_right 0 0 1 10 (174423483979417) true = box17503_11_gram1938_right := by decide +kernel

def box17503_11_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1938_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_11_gram1939_run0 : Option (Grid 11) := box17503_11_gram1939_run0Rows.map Grid.ofRows
theorem box17503_11_gram1939_run0_eq : (box17503_11_gram1938_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_11_gram1939_run0 := by decide +kernel

theorem box17503_11_gram1939_run : box17503_11_gram1938_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_11_gram1939_run0 :=
  box17503_11_gram1939_run0_eq

def box17503_11_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1939_run0 0 0 8 10 (-24707699522149) false).map Grid.toRows)
def box17503_11_gram1939_left : Option (Grid 11) := box17503_11_gram1939_leftRows.map Grid.ofRows
theorem box17503_11_gram1939_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1939_run0 0 0 8 10 (-24707699522149) false = box17503_11_gram1939_left := by decide +kernel

def box17503_11_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1939_run0 0 0 8 10 (-24707699522149) true).map Grid.toRows)
def box17503_11_gram1939_right : Option (Grid 11) := box17503_11_gram1939_rightRows.map Grid.ofRows
theorem box17503_11_gram1939_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1939_run0 0 0 8 10 (-24707699522149) true = box17503_11_gram1939_right := by decide +kernel

theorem box17503_11_gram1940_run : box17503_11_gram1939_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1939_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1939_left

def box17503_11_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1939_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1940_left : Option (Grid 11) := box17503_11_gram1940_leftRows.map Grid.ofRows
theorem box17503_11_gram1940_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1939_left 0 0 1 8 (175158244879040) false = box17503_11_gram1940_left := by decide +kernel

def box17503_11_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1939_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1940_right : Option (Grid 11) := box17503_11_gram1940_rightRows.map Grid.ofRows
theorem box17503_11_gram1940_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1939_left 0 0 1 8 (175158244879040) true = box17503_11_gram1940_right := by decide +kernel

def box17503_11_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1939_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
def box17503_11_gram1979_run0 : Option (Grid 11) := box17503_11_gram1979_run0Rows.map Grid.ofRows
theorem box17503_11_gram1979_run0_eq : (box17503_11_gram1939_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_11_gram1979_run0 := by decide +kernel

theorem box17503_11_gram1979_run : box17503_11_gram1939_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_11_gram1979_run0 :=
  box17503_11_gram1979_run0_eq

def box17503_11_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1979_run0 0 0 1 8 (175158244879040) false).map Grid.toRows)
def box17503_11_gram1979_left : Option (Grid 11) := box17503_11_gram1979_leftRows.map Grid.ofRows
theorem box17503_11_gram1979_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1979_run0 0 0 1 8 (175158244879040) false = box17503_11_gram1979_left := by decide +kernel

def box17503_11_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1979_run0 0 0 1 8 (175158244879040) true).map Grid.toRows)
def box17503_11_gram1979_right : Option (Grid 11) := box17503_11_gram1979_rightRows.map Grid.ofRows
theorem box17503_11_gram1979_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1979_run0 0 0 1 8 (175158244879040) true = box17503_11_gram1979_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
