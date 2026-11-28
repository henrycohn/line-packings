module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
def box17503_7_start : Option (Grid 11) := box17503_7_startRows.map Grid.ofRows
theorem box17503_7_start_eq : (some (angleStart row17503Pattern row17503Cuts (197226789392319, 197656654458315))) = box17503_7_start := by decide +kernel

def box17503_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_7_gram0_run0 : Option (Grid 11) := box17503_7_gram0_run0Rows.map Grid.ofRows
theorem box17503_7_gram0_run0_eq : (box17503_7_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130)) = box17503_7_gram0_run0 := by decide +kernel

def box17503_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210))).map Grid.toRows)
def box17503_7_gram0_run8 : Option (Grid 11) := box17503_7_gram0_run8Rows.map Grid.ofRows
theorem box17503_7_gram0_run8_eq : (box17503_7_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210)) = box17503_7_gram0_run8 := by decide +kernel

theorem box17503_7_gram0_run : box17503_7_start.bind (run row17503Orientation.signs 13 0x6120213032102130321021303210213032102130321040312130) = box17503_7_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6120213032102130321021303210213032102130321040312130 box17503_7_gram0_run0_eq (box17503_7_gram0_run8_eq)

def box17503_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram0_run8 0 0 1 10 (96285739566504) false).map Grid.toRows)
def box17503_7_gram0_left : Option (Grid 11) := box17503_7_gram0_leftRows.map Grid.ofRows
theorem box17503_7_gram0_left_eq : splitChild? row17503Orientation.signs box17503_7_gram0_run8 0 0 1 10 (96285739566504) false = box17503_7_gram0_left := by decide +kernel

def box17503_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram0_run8 0 0 1 10 (96285739566504) true).map Grid.toRows)
def box17503_7_gram0_right : Option (Grid 11) := box17503_7_gram0_rightRows.map Grid.ofRows
theorem box17503_7_gram0_right_eq : splitChild? row17503Orientation.signs box17503_7_gram0_run8 0 0 1 10 (96285739566504) true = box17503_7_gram0_right := by decide +kernel

theorem box17503_7_gram1_run : box17503_7_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram0_left

def box17503_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram0_left 0 0 8 10 (-96285739566505) false).map Grid.toRows)
def box17503_7_gram1_left : Option (Grid 11) := box17503_7_gram1_leftRows.map Grid.ofRows
theorem box17503_7_gram1_left_eq : splitChild? row17503Orientation.signs box17503_7_gram0_left 0 0 8 10 (-96285739566505) false = box17503_7_gram1_left := by decide +kernel

def box17503_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram0_left 0 0 8 10 (-96285739566505) true).map Grid.toRows)
def box17503_7_gram1_right : Option (Grid 11) := box17503_7_gram1_rightRows.map Grid.ofRows
theorem box17503_7_gram1_right_eq : splitChild? row17503Orientation.signs box17503_7_gram0_left 0 0 8 10 (-96285739566505) true = box17503_7_gram1_right := by decide +kernel

theorem box17503_7_gram2_run : box17503_7_gram1_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1_left

def box17503_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1_left 0 0 1 8 (99418900070405) false).map Grid.toRows)
def box17503_7_gram2_left : Option (Grid 11) := box17503_7_gram2_leftRows.map Grid.ofRows
theorem box17503_7_gram2_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1_left 0 0 1 8 (99418900070405) false = box17503_7_gram2_left := by decide +kernel

def box17503_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1_left 0 0 1 8 (99418900070405) true).map Grid.toRows)
def box17503_7_gram2_right : Option (Grid 11) := box17503_7_gram2_rightRows.map Grid.ofRows
theorem box17503_7_gram2_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1_left 0 0 1 8 (99418900070405) true = box17503_7_gram2_right := by decide +kernel

theorem box17503_7_gram30_run : box17503_7_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram2_right

def box17503_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram2_right 0 0 1 10 (45600282120599) false).map Grid.toRows)
def box17503_7_gram30_left : Option (Grid 11) := box17503_7_gram30_leftRows.map Grid.ofRows
theorem box17503_7_gram30_left_eq : splitChild? row17503Orientation.signs box17503_7_gram2_right 0 0 1 10 (45600282120599) false = box17503_7_gram30_left := by decide +kernel

def box17503_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram2_right 0 0 1 10 (45600282120599) true).map Grid.toRows)
def box17503_7_gram30_right : Option (Grid 11) := box17503_7_gram30_rightRows.map Grid.ofRows
theorem box17503_7_gram30_right_eq : splitChild? row17503Orientation.signs box17503_7_gram2_right 0 0 1 10 (45600282120599) true = box17503_7_gram30_right := by decide +kernel

theorem box17503_7_gram31_run : box17503_7_gram30_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram30_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram30_left

def box17503_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram30_left 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram31_left : Option (Grid 11) := box17503_7_gram31_leftRows.map Grid.ofRows
theorem box17503_7_gram31_left_eq : splitChild? row17503Orientation.signs box17503_7_gram30_left 0 0 8 10 (-146971197012410) false = box17503_7_gram31_left := by decide +kernel

def box17503_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram30_left 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram31_right : Option (Grid 11) := box17503_7_gram31_rightRows.map Grid.ofRows
theorem box17503_7_gram31_right_eq : splitChild? row17503Orientation.signs box17503_7_gram30_left 0 0 8 10 (-146971197012410) true = box17503_7_gram31_right := by decide +kernel

theorem box17503_7_gram96_run : box17503_7_gram30_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram30_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram30_right

def box17503_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram30_right 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram96_left : Option (Grid 11) := box17503_7_gram96_leftRows.map Grid.ofRows
theorem box17503_7_gram96_left_eq : splitChild? row17503Orientation.signs box17503_7_gram30_right 0 0 8 10 (-146971197012410) false = box17503_7_gram96_left := by decide +kernel

def box17503_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram30_right 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram96_right : Option (Grid 11) := box17503_7_gram96_rightRows.map Grid.ofRows
theorem box17503_7_gram96_right_eq : splitChild? row17503Orientation.signs box17503_7_gram30_right 0 0 8 10 (-146971197012410) true = box17503_7_gram96_right := by decide +kernel

def box17503_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram96_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_7_gram97_run0 : Option (Grid 11) := box17503_7_gram97_run0Rows.map Grid.ofRows
theorem box17503_7_gram97_run0_eq : (box17503_7_gram96_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5)) = box17503_7_gram97_run0 := by decide +kernel

def box17503_7_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram97_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_7_gram97_run8 : Option (Grid 11) := box17503_7_gram97_run8Rows.map Grid.ofRows
theorem box17503_7_gram97_run8_eq : (box17503_7_gram97_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_7_gram97_run8 := by decide +kernel

theorem box17503_7_gram97_run : box17503_7_gram96_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28582a5) = box17503_7_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28582a5 box17503_7_gram97_run0_eq (box17503_7_gram97_run8_eq)

def box17503_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram97_run8 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram97_left : Option (Grid 11) := box17503_7_gram97_leftRows.map Grid.ofRows
theorem box17503_7_gram97_left_eq : splitChild? row17503Orientation.signs box17503_7_gram97_run8 0 0 1 8 (148537777264360) false = box17503_7_gram97_left := by decide +kernel

def box17503_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram97_run8 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram97_right : Option (Grid 11) := box17503_7_gram97_rightRows.map Grid.ofRows
theorem box17503_7_gram97_right_eq : splitChild? row17503Orientation.signs box17503_7_gram97_run8 0 0 1 8 (148537777264360) true = box17503_7_gram97_right := by decide +kernel

theorem box17503_7_gram186_run : box17503_7_gram96_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram96_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram96_right

def box17503_7_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram96_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram186_left : Option (Grid 11) := box17503_7_gram186_leftRows.map Grid.ofRows
theorem box17503_7_gram186_left_eq : splitChild? row17503Orientation.signs box17503_7_gram96_right 0 0 1 8 (148537777264360) false = box17503_7_gram186_left := by decide +kernel

def box17503_7_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram96_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram186_right : Option (Grid 11) := box17503_7_gram186_rightRows.map Grid.ofRows
theorem box17503_7_gram186_right_eq : splitChild? row17503Orientation.signs box17503_7_gram96_right 0 0 1 8 (148537777264360) true = box17503_7_gram186_right := by decide +kernel

def box17503_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram186_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_7_gram214_run0 : Option (Grid 11) := box17503_7_gram214_run0Rows.map Grid.ofRows
theorem box17503_7_gram214_run0_eq : (box17503_7_gram186_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram214_run0 := by decide +kernel

theorem box17503_7_gram214_run : box17503_7_gram186_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram214_run0 :=
  box17503_7_gram214_run0_eq

def box17503_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram214_run0 0 0 1 10 (70943010843551) false).map Grid.toRows)
def box17503_7_gram214_left : Option (Grid 11) := box17503_7_gram214_leftRows.map Grid.ofRows
theorem box17503_7_gram214_left_eq : splitChild? row17503Orientation.signs box17503_7_gram214_run0 0 0 1 10 (70943010843551) false = box17503_7_gram214_left := by decide +kernel

def box17503_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram214_run0 0 0 1 10 (70943010843551) true).map Grid.toRows)
def box17503_7_gram214_right : Option (Grid 11) := box17503_7_gram214_rightRows.map Grid.ofRows
theorem box17503_7_gram214_right_eq : splitChild? row17503Orientation.signs box17503_7_gram214_run0 0 0 1 10 (70943010843551) true = box17503_7_gram214_right := by decide +kernel

def box17503_7_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram214_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_7_gram256_run0 : Option (Grid 11) := box17503_7_gram256_run0Rows.map Grid.ofRows
theorem box17503_7_gram256_run0_eq : (box17503_7_gram214_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_7_gram256_run0 := by decide +kernel

theorem box17503_7_gram256_run : box17503_7_gram214_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_7_gram256_run0 :=
  box17503_7_gram256_run0_eq

def box17503_7_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram256_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
def box17503_7_gram256_left : Option (Grid 11) := box17503_7_gram256_leftRows.map Grid.ofRows
theorem box17503_7_gram256_left_eq : splitChild? row17503Orientation.signs box17503_7_gram256_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram256_left := by decide +kernel

def box17503_7_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram256_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
def box17503_7_gram256_right : Option (Grid 11) := box17503_7_gram256_rightRows.map Grid.ofRows
theorem box17503_7_gram256_right_eq : splitChild? row17503Orientation.signs box17503_7_gram256_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram256_right := by decide +kernel

theorem box17503_7_gram315_run : box17503_7_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1_right

def box17503_7_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1_right 0 0 1 8 (99418900070405) false).map Grid.toRows)
def box17503_7_gram315_left : Option (Grid 11) := box17503_7_gram315_leftRows.map Grid.ofRows
theorem box17503_7_gram315_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1_right 0 0 1 8 (99418900070405) false = box17503_7_gram315_left := by decide +kernel

def box17503_7_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1_right 0 0 1 8 (99418900070405) true).map Grid.toRows)
def box17503_7_gram315_right : Option (Grid 11) := box17503_7_gram315_rightRows.map Grid.ofRows
theorem box17503_7_gram315_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1_right 0 0 1 8 (99418900070405) true = box17503_7_gram315_right := by decide +kernel

theorem box17503_7_gram321_run : box17503_7_gram315_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram315_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram315_right

def box17503_7_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram315_right 0 0 8 10 (-45600282120600) false).map Grid.toRows)
def box17503_7_gram321_left : Option (Grid 11) := box17503_7_gram321_leftRows.map Grid.ofRows
theorem box17503_7_gram321_left_eq : splitChild? row17503Orientation.signs box17503_7_gram315_right 0 0 8 10 (-45600282120600) false = box17503_7_gram321_left := by decide +kernel

def box17503_7_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram315_right 0 0 8 10 (-45600282120600) true).map Grid.toRows)
def box17503_7_gram321_right : Option (Grid 11) := box17503_7_gram321_rightRows.map Grid.ofRows
theorem box17503_7_gram321_right_eq : splitChild? row17503Orientation.signs box17503_7_gram315_right 0 0 8 10 (-45600282120600) true = box17503_7_gram321_right := by decide +kernel

theorem box17503_7_gram322_run : box17503_7_gram321_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram321_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram321_left

def box17503_7_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram321_left 0 0 1 10 (45600282120599) false).map Grid.toRows)
def box17503_7_gram322_left : Option (Grid 11) := box17503_7_gram322_leftRows.map Grid.ofRows
theorem box17503_7_gram322_left_eq : splitChild? row17503Orientation.signs box17503_7_gram321_left 0 0 1 10 (45600282120599) false = box17503_7_gram322_left := by decide +kernel

def box17503_7_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram321_left 0 0 1 10 (45600282120599) true).map Grid.toRows)
def box17503_7_gram322_right : Option (Grid 11) := box17503_7_gram322_rightRows.map Grid.ofRows
theorem box17503_7_gram322_right_eq : splitChild? row17503Orientation.signs box17503_7_gram321_left 0 0 1 10 (45600282120599) true = box17503_7_gram322_right := by decide +kernel

theorem box17503_7_gram330_run : box17503_7_gram322_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram322_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram322_right

def box17503_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram322_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram330_left : Option (Grid 11) := box17503_7_gram330_leftRows.map Grid.ofRows
theorem box17503_7_gram330_left_eq : splitChild? row17503Orientation.signs box17503_7_gram322_right 0 0 1 8 (148537777264360) false = box17503_7_gram330_left := by decide +kernel

def box17503_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram322_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram330_right : Option (Grid 11) := box17503_7_gram330_rightRows.map Grid.ofRows
theorem box17503_7_gram330_right_eq : splitChild? row17503Orientation.signs box17503_7_gram322_right 0 0 1 8 (148537777264360) true = box17503_7_gram330_right := by decide +kernel

def box17503_7_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_7_gram396_run0 : Option (Grid 11) := box17503_7_gram396_run0Rows.map Grid.ofRows
theorem box17503_7_gram396_run0_eq : (box17503_7_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_7_gram396_run0 := by decide +kernel

theorem box17503_7_gram396_run : box17503_7_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_7_gram396_run0 :=
  box17503_7_gram396_run0_eq

def box17503_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram396_run0 0 0 8 10 (-96285739566505) false).map Grid.toRows)
def box17503_7_gram396_left : Option (Grid 11) := box17503_7_gram396_leftRows.map Grid.ofRows
theorem box17503_7_gram396_left_eq : splitChild? row17503Orientation.signs box17503_7_gram396_run0 0 0 8 10 (-96285739566505) false = box17503_7_gram396_left := by decide +kernel

def box17503_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram396_run0 0 0 8 10 (-96285739566505) true).map Grid.toRows)
def box17503_7_gram396_right : Option (Grid 11) := box17503_7_gram396_rightRows.map Grid.ofRows
theorem box17503_7_gram396_right_eq : splitChild? row17503Orientation.signs box17503_7_gram396_run0 0 0 8 10 (-96285739566505) true = box17503_7_gram396_right := by decide +kernel

def box17503_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram396_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_7_gram397_run0 : Option (Grid 11) := box17503_7_gram397_run0Rows.map Grid.ofRows
theorem box17503_7_gram397_run0_eq : (box17503_7_gram396_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_7_gram397_run0 := by decide +kernel

theorem box17503_7_gram397_run : box17503_7_gram396_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_7_gram397_run0 :=
  box17503_7_gram397_run0_eq

def box17503_7_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram397_run0 0 0 1 8 (99418900070405) false).map Grid.toRows)
def box17503_7_gram397_left : Option (Grid 11) := box17503_7_gram397_leftRows.map Grid.ofRows
theorem box17503_7_gram397_left_eq : splitChild? row17503Orientation.signs box17503_7_gram397_run0 0 0 1 8 (99418900070405) false = box17503_7_gram397_left := by decide +kernel

def box17503_7_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram397_run0 0 0 1 8 (99418900070405) true).map Grid.toRows)
def box17503_7_gram397_right : Option (Grid 11) := box17503_7_gram397_rightRows.map Grid.ofRows
theorem box17503_7_gram397_right_eq : splitChild? row17503Orientation.signs box17503_7_gram397_run0 0 0 1 8 (99418900070405) true = box17503_7_gram397_right := by decide +kernel

def box17503_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram397_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_7_gram398_run0 : Option (Grid 11) := box17503_7_gram398_run0Rows.map Grid.ofRows
theorem box17503_7_gram398_run0_eq : (box17503_7_gram397_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_7_gram398_run0 := by decide +kernel

theorem box17503_7_gram398_run : box17503_7_gram397_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_7_gram398_run0 :=
  box17503_7_gram398_run0_eq

def box17503_7_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram398_run0 0 0 1 10 (146971197012409) false).map Grid.toRows)
def box17503_7_gram398_left : Option (Grid 11) := box17503_7_gram398_leftRows.map Grid.ofRows
theorem box17503_7_gram398_left_eq : splitChild? row17503Orientation.signs box17503_7_gram398_run0 0 0 1 10 (146971197012409) false = box17503_7_gram398_left := by decide +kernel

def box17503_7_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram398_run0 0 0 1 10 (146971197012409) true).map Grid.toRows)
def box17503_7_gram398_right : Option (Grid 11) := box17503_7_gram398_rightRows.map Grid.ofRows
theorem box17503_7_gram398_right_eq : splitChild? row17503Orientation.signs box17503_7_gram398_run0 0 0 1 10 (146971197012409) true = box17503_7_gram398_right := by decide +kernel

theorem box17503_7_gram399_run : box17503_7_gram398_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram398_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram398_left

def box17503_7_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram398_left 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram399_left : Option (Grid 11) := box17503_7_gram399_leftRows.map Grid.ofRows
theorem box17503_7_gram399_left_eq : splitChild? row17503Orientation.signs box17503_7_gram398_left 0 0 8 10 (-146971197012410) false = box17503_7_gram399_left := by decide +kernel

def box17503_7_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram398_left 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram399_right : Option (Grid 11) := box17503_7_gram399_rightRows.map Grid.ofRows
theorem box17503_7_gram399_right_eq : splitChild? row17503Orientation.signs box17503_7_gram398_left 0 0 8 10 (-146971197012410) true = box17503_7_gram399_right := by decide +kernel

def box17503_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram398_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_7_gram454_run0 : Option (Grid 11) := box17503_7_gram454_run0Rows.map Grid.ofRows
theorem box17503_7_gram454_run0_eq : (box17503_7_gram398_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram454_run0 := by decide +kernel

theorem box17503_7_gram454_run : box17503_7_gram398_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram454_run0 :=
  box17503_7_gram454_run0_eq

def box17503_7_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram454_run0 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram454_left : Option (Grid 11) := box17503_7_gram454_leftRows.map Grid.ofRows
theorem box17503_7_gram454_left_eq : splitChild? row17503Orientation.signs box17503_7_gram454_run0 0 0 8 10 (-146971197012410) false = box17503_7_gram454_left := by decide +kernel

def box17503_7_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram454_run0 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram454_right : Option (Grid 11) := box17503_7_gram454_rightRows.map Grid.ofRows
theorem box17503_7_gram454_right_eq : splitChild? row17503Orientation.signs box17503_7_gram454_run0 0 0 8 10 (-146971197012410) true = box17503_7_gram454_right := by decide +kernel

theorem box17503_7_gram478_run : box17503_7_gram454_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram454_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram454_right

def box17503_7_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram454_right 0 0 1 8 (50300022876450) false).map Grid.toRows)
def box17503_7_gram478_left : Option (Grid 11) := box17503_7_gram478_leftRows.map Grid.ofRows
theorem box17503_7_gram478_left_eq : splitChild? row17503Orientation.signs box17503_7_gram454_right 0 0 1 8 (50300022876450) false = box17503_7_gram478_left := by decide +kernel

def box17503_7_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram454_right 0 0 1 8 (50300022876450) true).map Grid.toRows)
def box17503_7_gram478_right : Option (Grid 11) := box17503_7_gram478_rightRows.map Grid.ofRows
theorem box17503_7_gram478_right_eq : splitChild? row17503Orientation.signs box17503_7_gram454_right 0 0 1 8 (50300022876450) true = box17503_7_gram478_right := by decide +kernel

theorem box17503_7_gram490_run : box17503_7_gram478_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram478_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram478_right

def box17503_7_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram478_right 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram490_left : Option (Grid 11) := box17503_7_gram490_leftRows.map Grid.ofRows
theorem box17503_7_gram490_left_eq : splitChild? row17503Orientation.signs box17503_7_gram478_right 0 0 1 10 (172313925735362) false = box17503_7_gram490_left := by decide +kernel

def box17503_7_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram478_right 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram490_right : Option (Grid 11) := box17503_7_gram490_rightRows.map Grid.ofRows
theorem box17503_7_gram490_right_eq : splitChild? row17503Orientation.signs box17503_7_gram478_right 0 0 1 10 (172313925735362) true = box17503_7_gram490_right := by decide +kernel

theorem box17503_7_gram529_run : box17503_7_gram397_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram397_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram397_right

def box17503_7_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram397_right 0 0 1 10 (146971197012409) false).map Grid.toRows)
def box17503_7_gram529_left : Option (Grid 11) := box17503_7_gram529_leftRows.map Grid.ofRows
theorem box17503_7_gram529_left_eq : splitChild? row17503Orientation.signs box17503_7_gram397_right 0 0 1 10 (146971197012409) false = box17503_7_gram529_left := by decide +kernel

def box17503_7_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram397_right 0 0 1 10 (146971197012409) true).map Grid.toRows)
def box17503_7_gram529_right : Option (Grid 11) := box17503_7_gram529_rightRows.map Grid.ofRows
theorem box17503_7_gram529_right_eq : splitChild? row17503Orientation.signs box17503_7_gram397_right 0 0 1 10 (146971197012409) true = box17503_7_gram529_right := by decide +kernel

theorem box17503_7_gram530_run : box17503_7_gram529_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram529_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram529_left

def box17503_7_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram529_left 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram530_left : Option (Grid 11) := box17503_7_gram530_leftRows.map Grid.ofRows
theorem box17503_7_gram530_left_eq : splitChild? row17503Orientation.signs box17503_7_gram529_left 0 0 8 10 (-146971197012410) false = box17503_7_gram530_left := by decide +kernel

def box17503_7_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram529_left 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram530_right : Option (Grid 11) := box17503_7_gram530_rightRows.map Grid.ofRows
theorem box17503_7_gram530_right_eq : splitChild? row17503Orientation.signs box17503_7_gram529_left 0 0 8 10 (-146971197012410) true = box17503_7_gram530_right := by decide +kernel

def box17503_7_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram530_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285))).map Grid.toRows)
def box17503_7_gram531_run0 : Option (Grid 11) := box17503_7_gram531_run0Rows.map Grid.ofRows
theorem box17503_7_gram531_run0_eq : (box17503_7_gram530_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285)) = box17503_7_gram531_run0 := by decide +kernel

theorem box17503_7_gram531_run : box17503_7_gram530_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285) = box17503_7_gram531_run0 :=
  box17503_7_gram531_run0_eq

def box17503_7_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram531_run0 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram531_left : Option (Grid 11) := box17503_7_gram531_leftRows.map Grid.ofRows
theorem box17503_7_gram531_left_eq : splitChild? row17503Orientation.signs box17503_7_gram531_run0 0 0 1 8 (148537777264360) false = box17503_7_gram531_left := by decide +kernel

def box17503_7_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram531_run0 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram531_right : Option (Grid 11) := box17503_7_gram531_rightRows.map Grid.ofRows
theorem box17503_7_gram531_right_eq : splitChild? row17503Orientation.signs box17503_7_gram531_run0 0 0 1 8 (148537777264360) true = box17503_7_gram531_right := by decide +kernel

theorem box17503_7_gram568_run : box17503_7_gram530_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram530_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram530_right

def box17503_7_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram530_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram568_left : Option (Grid 11) := box17503_7_gram568_leftRows.map Grid.ofRows
theorem box17503_7_gram568_left_eq : splitChild? row17503Orientation.signs box17503_7_gram530_right 0 0 1 8 (148537777264360) false = box17503_7_gram568_left := by decide +kernel

def box17503_7_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram530_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram568_right : Option (Grid 11) := box17503_7_gram568_rightRows.map Grid.ofRows
theorem box17503_7_gram568_right_eq : splitChild? row17503Orientation.signs box17503_7_gram530_right 0 0 1 8 (148537777264360) true = box17503_7_gram568_right := by decide +kernel

theorem box17503_7_gram569_run : box17503_7_gram568_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram568_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram568_left

def box17503_7_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram568_left 0 0 1 10 (121628468289456) false).map Grid.toRows)
def box17503_7_gram569_left : Option (Grid 11) := box17503_7_gram569_leftRows.map Grid.ofRows
theorem box17503_7_gram569_left_eq : splitChild? row17503Orientation.signs box17503_7_gram568_left 0 0 1 10 (121628468289456) false = box17503_7_gram569_left := by decide +kernel

def box17503_7_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram568_left 0 0 1 10 (121628468289456) true).map Grid.toRows)
def box17503_7_gram569_right : Option (Grid 11) := box17503_7_gram569_rightRows.map Grid.ofRows
theorem box17503_7_gram569_right_eq : splitChild? row17503Orientation.signs box17503_7_gram568_left 0 0 1 10 (121628468289456) true = box17503_7_gram569_right := by decide +kernel

def box17503_7_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram569_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_7_gram605_run0 : Option (Grid 11) := box17503_7_gram605_run0Rows.map Grid.ofRows
theorem box17503_7_gram605_run0_eq : (box17503_7_gram569_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram605_run0 := by decide +kernel

theorem box17503_7_gram605_run : box17503_7_gram569_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram605_run0 :=
  box17503_7_gram605_run0_eq

def box17503_7_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram605_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
def box17503_7_gram605_left : Option (Grid 11) := box17503_7_gram605_leftRows.map Grid.ofRows
theorem box17503_7_gram605_left_eq : splitChild? row17503Orientation.signs box17503_7_gram605_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram605_left := by decide +kernel

def box17503_7_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram605_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
def box17503_7_gram605_right : Option (Grid 11) := box17503_7_gram605_rightRows.map Grid.ofRows
theorem box17503_7_gram605_right_eq : splitChild? row17503Orientation.signs box17503_7_gram605_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram605_right := by decide +kernel

def box17503_7_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram568_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_7_gram658_run0 : Option (Grid 11) := box17503_7_gram658_run0Rows.map Grid.ofRows
theorem box17503_7_gram658_run0_eq : (box17503_7_gram568_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram658_run0 := by decide +kernel

theorem box17503_7_gram658_run : box17503_7_gram568_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram658_run0 :=
  box17503_7_gram658_run0_eq

def box17503_7_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram658_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
def box17503_7_gram658_left : Option (Grid 11) := box17503_7_gram658_leftRows.map Grid.ofRows
theorem box17503_7_gram658_left_eq : splitChild? row17503Orientation.signs box17503_7_gram658_run0 0 0 1 10 (121628468289456) false = box17503_7_gram658_left := by decide +kernel

def box17503_7_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram658_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
def box17503_7_gram658_right : Option (Grid 11) := box17503_7_gram658_rightRows.map Grid.ofRows
theorem box17503_7_gram658_right_eq : splitChild? row17503Orientation.signs box17503_7_gram658_run0 0 0 1 10 (121628468289456) true = box17503_7_gram658_right := by decide +kernel

theorem box17503_7_gram659_run : box17503_7_gram658_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram658_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram658_left

def box17503_7_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram658_left 0 0 8 10 (-121628468289458) false).map Grid.toRows)
def box17503_7_gram659_left : Option (Grid 11) := box17503_7_gram659_leftRows.map Grid.ofRows
theorem box17503_7_gram659_left_eq : splitChild? row17503Orientation.signs box17503_7_gram658_left 0 0 8 10 (-121628468289458) false = box17503_7_gram659_left := by decide +kernel

def box17503_7_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram658_left 0 0 8 10 (-121628468289458) true).map Grid.toRows)
def box17503_7_gram659_right : Option (Grid 11) := box17503_7_gram659_rightRows.map Grid.ofRows
theorem box17503_7_gram659_right_eq : splitChild? row17503Orientation.signs box17503_7_gram658_left 0 0 8 10 (-121628468289458) true = box17503_7_gram659_right := by decide +kernel

theorem box17503_7_gram757_run : box17503_7_gram529_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram529_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram529_right

def box17503_7_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram529_right 0 0 8 10 (-146971197012410) false).map Grid.toRows)
def box17503_7_gram757_left : Option (Grid 11) := box17503_7_gram757_leftRows.map Grid.ofRows
theorem box17503_7_gram757_left_eq : splitChild? row17503Orientation.signs box17503_7_gram529_right 0 0 8 10 (-146971197012410) false = box17503_7_gram757_left := by decide +kernel

def box17503_7_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram529_right 0 0 8 10 (-146971197012410) true).map Grid.toRows)
def box17503_7_gram757_right : Option (Grid 11) := box17503_7_gram757_rightRows.map Grid.ofRows
theorem box17503_7_gram757_right_eq : splitChild? row17503Orientation.signs box17503_7_gram529_right 0 0 8 10 (-146971197012410) true = box17503_7_gram757_right := by decide +kernel

theorem box17503_7_gram763_run : box17503_7_gram757_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram757_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram757_right

def box17503_7_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram757_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram763_left : Option (Grid 11) := box17503_7_gram763_leftRows.map Grid.ofRows
theorem box17503_7_gram763_left_eq : splitChild? row17503Orientation.signs box17503_7_gram757_right 0 0 1 8 (148537777264360) false = box17503_7_gram763_left := by decide +kernel

def box17503_7_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram757_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram763_right : Option (Grid 11) := box17503_7_gram763_rightRows.map Grid.ofRows
theorem box17503_7_gram763_right_eq : splitChild? row17503Orientation.signs box17503_7_gram757_right 0 0 1 8 (148537777264360) true = box17503_7_gram763_right := by decide +kernel

def box17503_7_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram763_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_7_gram764_run0 : Option (Grid 11) := box17503_7_gram764_run0Rows.map Grid.ofRows
theorem box17503_7_gram764_run0_eq : (box17503_7_gram763_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram764_run0 := by decide +kernel

theorem box17503_7_gram764_run : box17503_7_gram763_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram764_run0 :=
  box17503_7_gram764_run0_eq

def box17503_7_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram764_run0 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram764_left : Option (Grid 11) := box17503_7_gram764_leftRows.map Grid.ofRows
theorem box17503_7_gram764_left_eq : splitChild? row17503Orientation.signs box17503_7_gram764_run0 0 0 1 10 (172313925735362) false = box17503_7_gram764_left := by decide +kernel

def box17503_7_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram764_run0 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram764_right : Option (Grid 11) := box17503_7_gram764_rightRows.map Grid.ofRows
theorem box17503_7_gram764_right_eq : splitChild? row17503Orientation.signs box17503_7_gram764_run0 0 0 1 10 (172313925735362) true = box17503_7_gram764_right := by decide +kernel

theorem box17503_7_gram765_run : box17503_7_gram764_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram764_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram764_left

def box17503_7_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram764_left 0 0 8 10 (-121628468289458) false).map Grid.toRows)
def box17503_7_gram765_left : Option (Grid 11) := box17503_7_gram765_leftRows.map Grid.ofRows
theorem box17503_7_gram765_left_eq : splitChild? row17503Orientation.signs box17503_7_gram764_left 0 0 8 10 (-121628468289458) false = box17503_7_gram765_left := by decide +kernel

def box17503_7_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram764_left 0 0 8 10 (-121628468289458) true).map Grid.toRows)
def box17503_7_gram765_right : Option (Grid 11) := box17503_7_gram765_rightRows.map Grid.ofRows
theorem box17503_7_gram765_right_eq : splitChild? row17503Orientation.signs box17503_7_gram764_left 0 0 8 10 (-121628468289458) true = box17503_7_gram765_right := by decide +kernel

theorem box17503_7_gram830_run : box17503_7_gram396_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram396_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram396_right

def box17503_7_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram396_right 0 0 1 8 (99418900070405) false).map Grid.toRows)
def box17503_7_gram830_left : Option (Grid 11) := box17503_7_gram830_leftRows.map Grid.ofRows
theorem box17503_7_gram830_left_eq : splitChild? row17503Orientation.signs box17503_7_gram396_right 0 0 1 8 (99418900070405) false = box17503_7_gram830_left := by decide +kernel

def box17503_7_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram396_right 0 0 1 8 (99418900070405) true).map Grid.toRows)
def box17503_7_gram830_right : Option (Grid 11) := box17503_7_gram830_rightRows.map Grid.ofRows
theorem box17503_7_gram830_right_eq : splitChild? row17503Orientation.signs box17503_7_gram396_right 0 0 1 8 (99418900070405) true = box17503_7_gram830_right := by decide +kernel

theorem box17503_7_gram876_run : box17503_7_gram830_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram830_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram830_right

def box17503_7_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram830_right 0 0 1 10 (146971197012409) false).map Grid.toRows)
def box17503_7_gram876_left : Option (Grid 11) := box17503_7_gram876_leftRows.map Grid.ofRows
theorem box17503_7_gram876_left_eq : splitChild? row17503Orientation.signs box17503_7_gram830_right 0 0 1 10 (146971197012409) false = box17503_7_gram876_left := by decide +kernel

def box17503_7_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram830_right 0 0 1 10 (146971197012409) true).map Grid.toRows)
def box17503_7_gram876_right : Option (Grid 11) := box17503_7_gram876_rightRows.map Grid.ofRows
theorem box17503_7_gram876_right_eq : splitChild? row17503Orientation.signs box17503_7_gram830_right 0 0 1 10 (146971197012409) true = box17503_7_gram876_right := by decide +kernel

theorem box17503_7_gram877_run : box17503_7_gram876_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram876_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram876_left

def box17503_7_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram876_left 0 0 8 10 (-45600282120600) false).map Grid.toRows)
def box17503_7_gram877_left : Option (Grid 11) := box17503_7_gram877_leftRows.map Grid.ofRows
theorem box17503_7_gram877_left_eq : splitChild? row17503Orientation.signs box17503_7_gram876_left 0 0 8 10 (-45600282120600) false = box17503_7_gram877_left := by decide +kernel

def box17503_7_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram876_left 0 0 8 10 (-45600282120600) true).map Grid.toRows)
def box17503_7_gram877_right : Option (Grid 11) := box17503_7_gram877_rightRows.map Grid.ofRows
theorem box17503_7_gram877_right_eq : splitChild? row17503Orientation.signs box17503_7_gram876_left 0 0 8 10 (-45600282120600) true = box17503_7_gram877_right := by decide +kernel

theorem box17503_7_gram878_run : box17503_7_gram877_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram877_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram877_left

def box17503_7_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram877_left 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram878_left : Option (Grid 11) := box17503_7_gram878_leftRows.map Grid.ofRows
theorem box17503_7_gram878_left_eq : splitChild? row17503Orientation.signs box17503_7_gram877_left 0 0 1 8 (148537777264360) false = box17503_7_gram878_left := by decide +kernel

def box17503_7_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram877_left 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram878_right : Option (Grid 11) := box17503_7_gram878_rightRows.map Grid.ofRows
theorem box17503_7_gram878_right_eq : splitChild? row17503Orientation.signs box17503_7_gram877_left 0 0 1 8 (148537777264360) true = box17503_7_gram878_right := by decide +kernel

def box17503_7_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram878_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_7_gram928_run0 : Option (Grid 11) := box17503_7_gram928_run0Rows.map Grid.ofRows
theorem box17503_7_gram928_run0_eq : (box17503_7_gram878_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram928_run0 := by decide +kernel

theorem box17503_7_gram928_run : box17503_7_gram878_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram928_run0 :=
  box17503_7_gram928_run0_eq

def box17503_7_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram928_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
def box17503_7_gram928_left : Option (Grid 11) := box17503_7_gram928_leftRows.map Grid.ofRows
theorem box17503_7_gram928_left_eq : splitChild? row17503Orientation.signs box17503_7_gram928_run0 0 0 1 10 (121628468289456) false = box17503_7_gram928_left := by decide +kernel

def box17503_7_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram928_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
def box17503_7_gram928_right : Option (Grid 11) := box17503_7_gram928_rightRows.map Grid.ofRows
theorem box17503_7_gram928_right_eq : splitChild? row17503Orientation.signs box17503_7_gram928_run0 0 0 1 10 (121628468289456) true = box17503_7_gram928_right := by decide +kernel

def box17503_7_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram928_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_7_gram929_run0 : Option (Grid 11) := box17503_7_gram929_run0Rows.map Grid.ofRows
theorem box17503_7_gram929_run0_eq : (box17503_7_gram928_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_7_gram929_run0 := by decide +kernel

theorem box17503_7_gram929_run : box17503_7_gram928_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_7_gram929_run0 :=
  box17503_7_gram929_run0_eq

def box17503_7_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
def box17503_7_gram929_left : Option (Grid 11) := box17503_7_gram929_leftRows.map Grid.ofRows
theorem box17503_7_gram929_left_eq : splitChild? row17503Orientation.signs box17503_7_gram929_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram929_left := by decide +kernel

def box17503_7_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram929_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
def box17503_7_gram929_right : Option (Grid 11) := box17503_7_gram929_rightRows.map Grid.ofRows
theorem box17503_7_gram929_right_eq : splitChild? row17503Orientation.signs box17503_7_gram929_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram929_right := by decide +kernel

def box17503_7_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram928_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_7_gram990_run0 : Option (Grid 11) := box17503_7_gram990_run0Rows.map Grid.ofRows
theorem box17503_7_gram990_run0_eq : (box17503_7_gram928_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram990_run0 := by decide +kernel

theorem box17503_7_gram990_run : box17503_7_gram928_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram990_run0 :=
  box17503_7_gram990_run0_eq

def box17503_7_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
def box17503_7_gram990_left : Option (Grid 11) := box17503_7_gram990_leftRows.map Grid.ofRows
theorem box17503_7_gram990_left_eq : splitChild? row17503Orientation.signs box17503_7_gram990_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram990_left := by decide +kernel

def box17503_7_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
def box17503_7_gram990_right : Option (Grid 11) := box17503_7_gram990_rightRows.map Grid.ofRows
theorem box17503_7_gram990_right_eq : splitChild? row17503Orientation.signs box17503_7_gram990_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram990_right := by decide +kernel

theorem box17503_7_gram991_run : box17503_7_gram990_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram990_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram990_left

def box17503_7_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_left 0 0 1 8 (173097215861337) false).map Grid.toRows)
def box17503_7_gram991_left : Option (Grid 11) := box17503_7_gram991_leftRows.map Grid.ofRows
theorem box17503_7_gram991_left_eq : splitChild? row17503Orientation.signs box17503_7_gram990_left 0 0 1 8 (173097215861337) false = box17503_7_gram991_left := by decide +kernel

def box17503_7_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_left 0 0 1 8 (173097215861337) true).map Grid.toRows)
def box17503_7_gram991_right : Option (Grid 11) := box17503_7_gram991_rightRows.map Grid.ofRows
theorem box17503_7_gram991_right_eq : splitChild? row17503Orientation.signs box17503_7_gram990_left 0 0 1 8 (173097215861337) true = box17503_7_gram991_right := by decide +kernel

theorem box17503_7_gram1022_run : box17503_7_gram990_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram990_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram990_right

def box17503_7_gram1022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
def box17503_7_gram1022_left : Option (Grid 11) := box17503_7_gram1022_leftRows.map Grid.ofRows
theorem box17503_7_gram1022_left_eq : splitChild? row17503Orientation.signs box17503_7_gram990_right 0 0 1 8 (173097215861337) false = box17503_7_gram1022_left := by decide +kernel

def box17503_7_gram1022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram990_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
def box17503_7_gram1022_right : Option (Grid 11) := box17503_7_gram1022_rightRows.map Grid.ofRows
theorem box17503_7_gram1022_right_eq : splitChild? row17503Orientation.signs box17503_7_gram990_right 0 0 1 8 (173097215861337) true = box17503_7_gram1022_right := by decide +kernel

theorem box17503_7_gram1061_run : box17503_7_gram877_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram877_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram877_right

def box17503_7_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram877_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram1061_left : Option (Grid 11) := box17503_7_gram1061_leftRows.map Grid.ofRows
theorem box17503_7_gram1061_left_eq : splitChild? row17503Orientation.signs box17503_7_gram877_right 0 0 1 8 (148537777264360) false = box17503_7_gram1061_left := by decide +kernel

def box17503_7_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram877_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram1061_right : Option (Grid 11) := box17503_7_gram1061_rightRows.map Grid.ofRows
theorem box17503_7_gram1061_right_eq : splitChild? row17503Orientation.signs box17503_7_gram877_right 0 0 1 8 (148537777264360) true = box17503_7_gram1061_right := by decide +kernel

def box17503_7_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1061_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_7_gram1083_run0 : Option (Grid 11) := box17503_7_gram1083_run0Rows.map Grid.ofRows
theorem box17503_7_gram1083_run0_eq : (box17503_7_gram1061_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram1083_run0 := by decide +kernel

theorem box17503_7_gram1083_run : box17503_7_gram1061_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram1083_run0 :=
  box17503_7_gram1083_run0_eq

def box17503_7_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1083_run0 0 0 8 10 (-20257553397647) false).map Grid.toRows)
def box17503_7_gram1083_left : Option (Grid 11) := box17503_7_gram1083_leftRows.map Grid.ofRows
theorem box17503_7_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1083_run0 0 0 8 10 (-20257553397647) false = box17503_7_gram1083_left := by decide +kernel

def box17503_7_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1083_run0 0 0 8 10 (-20257553397647) true).map Grid.toRows)
def box17503_7_gram1083_right : Option (Grid 11) := box17503_7_gram1083_rightRows.map Grid.ofRows
theorem box17503_7_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1083_run0 0 0 8 10 (-20257553397647) true = box17503_7_gram1083_right := by decide +kernel

theorem box17503_7_gram1084_run : box17503_7_gram1083_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1083_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1083_left

def box17503_7_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1083_left 0 0 1 10 (121628468289456) false).map Grid.toRows)
def box17503_7_gram1084_left : Option (Grid 11) := box17503_7_gram1084_leftRows.map Grid.ofRows
theorem box17503_7_gram1084_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1083_left 0 0 1 10 (121628468289456) false = box17503_7_gram1084_left := by decide +kernel

def box17503_7_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1083_left 0 0 1 10 (121628468289456) true).map Grid.toRows)
def box17503_7_gram1084_right : Option (Grid 11) := box17503_7_gram1084_rightRows.map Grid.ofRows
theorem box17503_7_gram1084_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1083_left 0 0 1 10 (121628468289456) true = box17503_7_gram1084_right := by decide +kernel

def box17503_7_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1083_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_7_gram1135_run0 : Option (Grid 11) := box17503_7_gram1135_run0Rows.map Grid.ofRows
theorem box17503_7_gram1135_run0_eq : (box17503_7_gram1083_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_7_gram1135_run0 := by decide +kernel

theorem box17503_7_gram1135_run : box17503_7_gram1083_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_7_gram1135_run0 :=
  box17503_7_gram1135_run0_eq

def box17503_7_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1135_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
def box17503_7_gram1135_left : Option (Grid 11) := box17503_7_gram1135_leftRows.map Grid.ofRows
theorem box17503_7_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1135_run0 0 0 1 10 (121628468289456) false = box17503_7_gram1135_left := by decide +kernel

def box17503_7_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1135_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
def box17503_7_gram1135_right : Option (Grid 11) := box17503_7_gram1135_rightRows.map Grid.ofRows
theorem box17503_7_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1135_run0 0 0 1 10 (121628468289456) true = box17503_7_gram1135_right := by decide +kernel

def box17503_7_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram876_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_7_gram1166_run0 : Option (Grid 11) := box17503_7_gram1166_run0Rows.map Grid.ofRows
theorem box17503_7_gram1166_run0_eq : (box17503_7_gram876_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_7_gram1166_run0 := by decide +kernel

theorem box17503_7_gram1166_run : box17503_7_gram876_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_7_gram1166_run0 :=
  box17503_7_gram1166_run0_eq

def box17503_7_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_run0 0 0 8 10 (-45600282120600) false).map Grid.toRows)
def box17503_7_gram1166_left : Option (Grid 11) := box17503_7_gram1166_leftRows.map Grid.ofRows
theorem box17503_7_gram1166_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_run0 0 0 8 10 (-45600282120600) false = box17503_7_gram1166_left := by decide +kernel

def box17503_7_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_run0 0 0 8 10 (-45600282120600) true).map Grid.toRows)
def box17503_7_gram1166_right : Option (Grid 11) := box17503_7_gram1166_rightRows.map Grid.ofRows
theorem box17503_7_gram1166_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_run0 0 0 8 10 (-45600282120600) true = box17503_7_gram1166_right := by decide +kernel

theorem box17503_7_gram1167_run : box17503_7_gram1166_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1166_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1166_left

def box17503_7_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_left 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram1167_left : Option (Grid 11) := box17503_7_gram1167_leftRows.map Grid.ofRows
theorem box17503_7_gram1167_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_left 0 0 1 8 (148537777264360) false = box17503_7_gram1167_left := by decide +kernel

def box17503_7_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_left 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram1167_right : Option (Grid 11) := box17503_7_gram1167_rightRows.map Grid.ofRows
theorem box17503_7_gram1167_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_left 0 0 1 8 (148537777264360) true = box17503_7_gram1167_right := by decide +kernel

theorem box17503_7_gram1168_run : box17503_7_gram1167_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1167_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1167_left

def box17503_7_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1167_left 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram1168_left : Option (Grid 11) := box17503_7_gram1168_leftRows.map Grid.ofRows
theorem box17503_7_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1167_left 0 0 1 10 (172313925735362) false = box17503_7_gram1168_left := by decide +kernel

def box17503_7_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1167_left 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram1168_right : Option (Grid 11) := box17503_7_gram1168_rightRows.map Grid.ofRows
theorem box17503_7_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1167_left 0 0 1 10 (172313925735362) true = box17503_7_gram1168_right := by decide +kernel

theorem box17503_7_gram1169_run : box17503_7_gram1168_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1168_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1168_left

def box17503_7_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1168_left 0 0 8 10 (-70943010843553) false).map Grid.toRows)
def box17503_7_gram1169_left : Option (Grid 11) := box17503_7_gram1169_leftRows.map Grid.ofRows
theorem box17503_7_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1168_left 0 0 8 10 (-70943010843553) false = box17503_7_gram1169_left := by decide +kernel

def box17503_7_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1168_left 0 0 8 10 (-70943010843553) true).map Grid.toRows)
def box17503_7_gram1169_right : Option (Grid 11) := box17503_7_gram1169_rightRows.map Grid.ofRows
theorem box17503_7_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1168_left 0 0 8 10 (-70943010843553) true = box17503_7_gram1169_right := by decide +kernel

def box17503_7_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1168_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_7_gram1214_run0 : Option (Grid 11) := box17503_7_gram1214_run0Rows.map Grid.ofRows
theorem box17503_7_gram1214_run0_eq : (box17503_7_gram1168_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_7_gram1214_run0 := by decide +kernel

theorem box17503_7_gram1214_run : box17503_7_gram1168_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_7_gram1214_run0 :=
  box17503_7_gram1214_run0_eq

def box17503_7_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_run0 0 0 8 10 (-70943010843553) false).map Grid.toRows)
def box17503_7_gram1214_left : Option (Grid 11) := box17503_7_gram1214_leftRows.map Grid.ofRows
theorem box17503_7_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_run0 0 0 8 10 (-70943010843553) false = box17503_7_gram1214_left := by decide +kernel

def box17503_7_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_run0 0 0 8 10 (-70943010843553) true).map Grid.toRows)
def box17503_7_gram1214_right : Option (Grid 11) := box17503_7_gram1214_rightRows.map Grid.ofRows
theorem box17503_7_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_run0 0 0 8 10 (-70943010843553) true = box17503_7_gram1214_right := by decide +kernel

def box17503_7_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1167_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_7_gram1263_run0 : Option (Grid 11) := box17503_7_gram1263_run0Rows.map Grid.ofRows
theorem box17503_7_gram1263_run0_eq : (box17503_7_gram1167_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram1263_run0 := by decide +kernel

theorem box17503_7_gram1263_run : box17503_7_gram1167_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram1263_run0 :=
  box17503_7_gram1263_run0_eq

def box17503_7_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1263_run0 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram1263_left : Option (Grid 11) := box17503_7_gram1263_leftRows.map Grid.ofRows
theorem box17503_7_gram1263_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1263_run0 0 0 1 10 (172313925735362) false = box17503_7_gram1263_left := by decide +kernel

def box17503_7_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1263_run0 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram1263_right : Option (Grid 11) := box17503_7_gram1263_rightRows.map Grid.ofRows
theorem box17503_7_gram1263_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1263_run0 0 0 1 10 (172313925735362) true = box17503_7_gram1263_right := by decide +kernel

theorem box17503_7_gram1264_run : box17503_7_gram1263_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1263_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1263_left

def box17503_7_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1263_left 0 0 8 10 (-70943010843553) false).map Grid.toRows)
def box17503_7_gram1264_left : Option (Grid 11) := box17503_7_gram1264_leftRows.map Grid.ofRows
theorem box17503_7_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1263_left 0 0 8 10 (-70943010843553) false = box17503_7_gram1264_left := by decide +kernel

def box17503_7_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1263_left 0 0 8 10 (-70943010843553) true).map Grid.toRows)
def box17503_7_gram1264_right : Option (Grid 11) := box17503_7_gram1264_rightRows.map Grid.ofRows
theorem box17503_7_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1263_left 0 0 8 10 (-70943010843553) true = box17503_7_gram1264_right := by decide +kernel

theorem box17503_7_gram1320_run : box17503_7_gram1166_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1166_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1166_right

def box17503_7_gram1320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
def box17503_7_gram1320_left : Option (Grid 11) := box17503_7_gram1320_leftRows.map Grid.ofRows
theorem box17503_7_gram1320_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_right 0 0 1 8 (148537777264360) false = box17503_7_gram1320_left := by decide +kernel

def box17503_7_gram1320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1166_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
def box17503_7_gram1320_right : Option (Grid 11) := box17503_7_gram1320_rightRows.map Grid.ofRows
theorem box17503_7_gram1320_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1166_right 0 0 1 8 (148537777264360) true = box17503_7_gram1320_right := by decide +kernel

def box17503_7_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1320_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_7_gram1321_run0 : Option (Grid 11) := box17503_7_gram1321_run0Rows.map Grid.ofRows
theorem box17503_7_gram1321_run0_eq : (box17503_7_gram1320_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_7_gram1321_run0 := by decide +kernel

theorem box17503_7_gram1321_run : box17503_7_gram1320_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_7_gram1321_run0 :=
  box17503_7_gram1321_run0_eq

def box17503_7_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1321_run0 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram1321_left : Option (Grid 11) := box17503_7_gram1321_leftRows.map Grid.ofRows
theorem box17503_7_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1321_run0 0 0 1 10 (172313925735362) false = box17503_7_gram1321_left := by decide +kernel

def box17503_7_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1321_run0 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram1321_right : Option (Grid 11) := box17503_7_gram1321_rightRows.map Grid.ofRows
theorem box17503_7_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1321_run0 0 0 1 10 (172313925735362) true = box17503_7_gram1321_right := by decide +kernel

theorem box17503_7_gram1378_run : box17503_7_gram1320_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1320_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1320_right

def box17503_7_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1320_right 0 0 1 10 (172313925735362) false).map Grid.toRows)
def box17503_7_gram1378_left : Option (Grid 11) := box17503_7_gram1378_leftRows.map Grid.ofRows
theorem box17503_7_gram1378_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1320_right 0 0 1 10 (172313925735362) false = box17503_7_gram1378_left := by decide +kernel

def box17503_7_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1320_right 0 0 1 10 (172313925735362) true).map Grid.toRows)
def box17503_7_gram1378_right : Option (Grid 11) := box17503_7_gram1378_rightRows.map Grid.ofRows
theorem box17503_7_gram1378_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1320_right 0 0 1 10 (172313925735362) true = box17503_7_gram1378_right := by decide +kernel

theorem box17503_7_gram1379_run : box17503_7_gram1378_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1378_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1378_left

def box17503_7_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1378_left 0 0 8 10 (-20257553397647) false).map Grid.toRows)
def box17503_7_gram1379_left : Option (Grid 11) := box17503_7_gram1379_leftRows.map Grid.ofRows
theorem box17503_7_gram1379_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1378_left 0 0 8 10 (-20257553397647) false = box17503_7_gram1379_left := by decide +kernel

def box17503_7_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1378_left 0 0 8 10 (-20257553397647) true).map Grid.toRows)
def box17503_7_gram1379_right : Option (Grid 11) := box17503_7_gram1379_rightRows.map Grid.ofRows
theorem box17503_7_gram1379_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1378_left 0 0 8 10 (-20257553397647) true = box17503_7_gram1379_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
