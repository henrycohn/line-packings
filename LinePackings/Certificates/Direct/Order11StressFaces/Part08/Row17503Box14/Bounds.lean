module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
def box17503_14_start : Option (Grid 11) := box17503_14_startRows.map Grid.ofRows
theorem box17503_14_start_eq : (some (angleStart row17503Pattern row17503Cuts (200235844854287, 200665709920282))) = box17503_14_start := by decide +kernel

def box17503_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321021304031))).map Grid.toRows)
def box17503_14_gram0_run0 : Option (Grid 11) := box17503_14_gram0_run0Rows.map Grid.ofRows
theorem box17503_14_gram0_run0_eq : (box17503_14_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321021304031)) = box17503_14_gram0_run0 := by decide +kernel

def box17503_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210))).map Grid.toRows)
def box17503_14_gram0_run8 : Option (Grid 11) := box17503_14_gram0_run8Rows.map Grid.ofRows
theorem box17503_14_gram0_run8_eq : (box17503_14_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210)) = box17503_14_gram0_run8 := by decide +kernel

theorem box17503_14_gram0_run : box17503_14_start.bind (run row17503Orientation.signs 13 0x6120213032102130321021303210213032102130321021304031) = box17503_14_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6120213032102130321021303210213032102130321021304031 box17503_14_gram0_run0_eq (box17503_14_gram0_run8_eq)

def box17503_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram0_run8 0 0 1 10 (102039267064658) false).map Grid.toRows)
def box17503_14_gram0_left : Option (Grid 11) := box17503_14_gram0_leftRows.map Grid.ofRows
theorem box17503_14_gram0_left_eq : splitChild? row17503Orientation.signs box17503_14_gram0_run8 0 0 1 10 (102039267064658) false = box17503_14_gram0_left := by decide +kernel

def box17503_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram0_run8 0 0 1 10 (102039267064658) true).map Grid.toRows)
def box17503_14_gram0_right : Option (Grid 11) := box17503_14_gram0_rightRows.map Grid.ofRows
theorem box17503_14_gram0_right_eq : splitChild? row17503Orientation.signs box17503_14_gram0_run8 0 0 1 10 (102039267064658) true = box17503_14_gram0_right := by decide +kernel

theorem box17503_14_gram1_run : box17503_14_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram0_left

def box17503_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram0_left 0 0 8 10 (-102039267064658) false).map Grid.toRows)
def box17503_14_gram1_left : Option (Grid 11) := box17503_14_gram1_leftRows.map Grid.ofRows
theorem box17503_14_gram1_left_eq : splitChild? row17503Orientation.signs box17503_14_gram0_left 0 0 8 10 (-102039267064658) false = box17503_14_gram1_left := by decide +kernel

def box17503_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram0_left 0 0 8 10 (-102039267064658) true).map Grid.toRows)
def box17503_14_gram1_right : Option (Grid 11) := box17503_14_gram1_rightRows.map Grid.ofRows
theorem box17503_14_gram1_right_eq : splitChild? row17503Orientation.signs box17503_14_gram0_left 0 0 8 10 (-102039267064658) true = box17503_14_gram1_right := by decide +kernel

def box17503_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_14_gram2_run0 : Option (Grid 11) := box17503_14_gram2_run0Rows.map Grid.ofRows
theorem box17503_14_gram2_run0_eq : (box17503_14_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_14_gram2_run0 := by decide +kernel

theorem box17503_14_gram2_run : box17503_14_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_14_gram2_run0 :=
  box17503_14_gram2_run0_eq

def box17503_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2_run0 0 0 1 8 (104838271836973) false).map Grid.toRows)
def box17503_14_gram2_left : Option (Grid 11) := box17503_14_gram2_leftRows.map Grid.ofRows
theorem box17503_14_gram2_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2_run0 0 0 1 8 (104838271836973) false = box17503_14_gram2_left := by decide +kernel

def box17503_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2_run0 0 0 1 8 (104838271836973) true).map Grid.toRows)
def box17503_14_gram2_right : Option (Grid 11) := box17503_14_gram2_rightRows.map Grid.ofRows
theorem box17503_14_gram2_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2_run0 0 0 1 8 (104838271836973) true = box17503_14_gram2_right := by decide +kernel

theorem box17503_14_gram48_run : box17503_14_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2_right

def box17503_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2_right 0 0 1 10 (52726045636846) false).map Grid.toRows)
def box17503_14_gram48_left : Option (Grid 11) := box17503_14_gram48_leftRows.map Grid.ofRows
theorem box17503_14_gram48_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2_right 0 0 1 10 (52726045636846) false = box17503_14_gram48_left := by decide +kernel

def box17503_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2_right 0 0 1 10 (52726045636846) true).map Grid.toRows)
def box17503_14_gram48_right : Option (Grid 11) := box17503_14_gram48_rightRows.map Grid.ofRows
theorem box17503_14_gram48_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2_right 0 0 1 10 (52726045636846) true = box17503_14_gram48_right := by decide +kernel

theorem box17503_14_gram49_run : box17503_14_gram48_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram48_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram48_left

def box17503_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram48_left 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram49_left : Option (Grid 11) := box17503_14_gram49_leftRows.map Grid.ofRows
theorem box17503_14_gram49_left_eq : splitChild? row17503Orientation.signs box17503_14_gram48_left 0 0 8 10 (-151352488492470) false = box17503_14_gram49_left := by decide +kernel

def box17503_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram48_left 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram49_right : Option (Grid 11) := box17503_14_gram49_rightRows.map Grid.ofRows
theorem box17503_14_gram49_right_eq : splitChild? row17503Orientation.signs box17503_14_gram48_left 0 0 8 10 (-151352488492470) true = box17503_14_gram49_right := by decide +kernel

def box17503_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram49_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285))).map Grid.toRows)
def box17503_14_gram50_run0 : Option (Grid 11) := box17503_14_gram50_run0Rows.map Grid.ofRows
theorem box17503_14_gram50_run0_eq : (box17503_14_gram49_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285)) = box17503_14_gram50_run0 := by decide +kernel

theorem box17503_14_gram50_run : box17503_14_gram49_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28584a582a5a285) = box17503_14_gram50_run0 :=
  box17503_14_gram50_run0_eq

def box17503_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram50_run0 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram50_left : Option (Grid 11) := box17503_14_gram50_leftRows.map Grid.ofRows
theorem box17503_14_gram50_left_eq : splitChild? row17503Orientation.signs box17503_14_gram50_run0 0 0 1 8 (152751990878627) false = box17503_14_gram50_left := by decide +kernel

def box17503_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram50_run0 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram50_right : Option (Grid 11) := box17503_14_gram50_rightRows.map Grid.ofRows
theorem box17503_14_gram50_right_eq : splitChild? row17503Orientation.signs box17503_14_gram50_run0 0 0 1 8 (152751990878627) true = box17503_14_gram50_right := by decide +kernel

def box17503_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram49_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
def box17503_14_gram113_run0 : Option (Grid 11) := box17503_14_gram113_run0Rows.map Grid.ofRows
theorem box17503_14_gram113_run0_eq : (box17503_14_gram49_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_14_gram113_run0 := by decide +kernel

theorem box17503_14_gram113_run : box17503_14_gram49_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_14_gram113_run0 :=
  box17503_14_gram113_run0_eq

def box17503_14_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram113_run0 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram113_left : Option (Grid 11) := box17503_14_gram113_leftRows.map Grid.ofRows
theorem box17503_14_gram113_left_eq : splitChild? row17503Orientation.signs box17503_14_gram113_run0 0 0 1 8 (152751990878627) false = box17503_14_gram113_left := by decide +kernel

def box17503_14_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram113_run0 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram113_right : Option (Grid 11) := box17503_14_gram113_rightRows.map Grid.ofRows
theorem box17503_14_gram113_right_eq : splitChild? row17503Orientation.signs box17503_14_gram113_run0 0 0 1 8 (152751990878627) true = box17503_14_gram113_right := by decide +kernel

def box17503_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram113_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram125_run0 : Option (Grid 11) := box17503_14_gram125_run0Rows.map Grid.ofRows
theorem box17503_14_gram125_run0_eq : (box17503_14_gram113_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram125_run0 := by decide +kernel

theorem box17503_14_gram125_run : box17503_14_gram113_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram125_run0 :=
  box17503_14_gram125_run0_eq

def box17503_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_run0 0 0 1 10 (28069434922940) false).map Grid.toRows)
def box17503_14_gram125_left : Option (Grid 11) := box17503_14_gram125_leftRows.map Grid.ofRows
theorem box17503_14_gram125_left_eq : splitChild? row17503Orientation.signs box17503_14_gram125_run0 0 0 1 10 (28069434922940) false = box17503_14_gram125_left := by decide +kernel

def box17503_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram125_run0 0 0 1 10 (28069434922940) true).map Grid.toRows)
def box17503_14_gram125_right : Option (Grid 11) := box17503_14_gram125_rightRows.map Grid.ofRows
theorem box17503_14_gram125_right_eq : splitChild? row17503Orientation.signs box17503_14_gram125_run0 0 0 1 10 (28069434922940) true = box17503_14_gram125_right := by decide +kernel

theorem box17503_14_gram172_run : box17503_14_gram48_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram48_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram48_right

def box17503_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram48_right 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram172_left : Option (Grid 11) := box17503_14_gram172_leftRows.map Grid.ofRows
theorem box17503_14_gram172_left_eq : splitChild? row17503Orientation.signs box17503_14_gram48_right 0 0 8 10 (-151352488492470) false = box17503_14_gram172_left := by decide +kernel

def box17503_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram48_right 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram172_right : Option (Grid 11) := box17503_14_gram172_rightRows.map Grid.ofRows
theorem box17503_14_gram172_right_eq : splitChild? row17503Orientation.signs box17503_14_gram48_right 0 0 8 10 (-151352488492470) true = box17503_14_gram172_right := by decide +kernel

def box17503_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram172_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_14_gram173_run0 : Option (Grid 11) := box17503_14_gram173_run0Rows.map Grid.ofRows
theorem box17503_14_gram173_run0_eq : (box17503_14_gram172_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285)) = box17503_14_gram173_run0 := by decide +kernel

theorem box17503_14_gram173_run : box17503_14_gram172_left.bind (run row17503Orientation.signs 7 0xa28582a5a28582a5a28582a5a285) = box17503_14_gram173_run0 :=
  box17503_14_gram173_run0_eq

def box17503_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram173_run0 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram173_left : Option (Grid 11) := box17503_14_gram173_leftRows.map Grid.ofRows
theorem box17503_14_gram173_left_eq : splitChild? row17503Orientation.signs box17503_14_gram173_run0 0 0 1 8 (152751990878627) false = box17503_14_gram173_left := by decide +kernel

def box17503_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram173_run0 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram173_right : Option (Grid 11) := box17503_14_gram173_rightRows.map Grid.ofRows
theorem box17503_14_gram173_right_eq : splitChild? row17503Orientation.signs box17503_14_gram173_run0 0 0 1 8 (152751990878627) true = box17503_14_gram173_right := by decide +kernel

theorem box17503_14_gram174_run : box17503_14_gram173_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram173_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram173_left

def box17503_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram173_left 0 0 1 10 (77382656350752) false).map Grid.toRows)
def box17503_14_gram174_left : Option (Grid 11) := box17503_14_gram174_leftRows.map Grid.ofRows
theorem box17503_14_gram174_left_eq : splitChild? row17503Orientation.signs box17503_14_gram173_left 0 0 1 10 (77382656350752) false = box17503_14_gram174_left := by decide +kernel

def box17503_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram173_left 0 0 1 10 (77382656350752) true).map Grid.toRows)
def box17503_14_gram174_right : Option (Grid 11) := box17503_14_gram174_rightRows.map Grid.ofRows
theorem box17503_14_gram174_right_eq : splitChild? row17503Orientation.signs box17503_14_gram173_left 0 0 1 10 (77382656350752) true = box17503_14_gram174_right := by decide +kernel

def box17503_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram174_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
def box17503_14_gram212_run0 : Option (Grid 11) := box17503_14_gram212_run0Rows.map Grid.ofRows
theorem box17503_14_gram212_run0_eq : (box17503_14_gram174_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram212_run0 := by decide +kernel

theorem box17503_14_gram212_run : box17503_14_gram174_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram212_run0 :=
  box17503_14_gram212_run0_eq

def box17503_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram212_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
def box17503_14_gram212_left : Option (Grid 11) := box17503_14_gram212_leftRows.map Grid.ofRows
theorem box17503_14_gram212_left_eq : splitChild? row17503Orientation.signs box17503_14_gram212_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram212_left := by decide +kernel

def box17503_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram212_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
def box17503_14_gram212_right : Option (Grid 11) := box17503_14_gram212_rightRows.map Grid.ofRows
theorem box17503_14_gram212_right_eq : splitChild? row17503Orientation.signs box17503_14_gram212_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram212_right := by decide +kernel

theorem box17503_14_gram300_run : box17503_14_gram172_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram172_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram172_right

def box17503_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram172_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram300_left : Option (Grid 11) := box17503_14_gram300_leftRows.map Grid.ofRows
theorem box17503_14_gram300_left_eq : splitChild? row17503Orientation.signs box17503_14_gram172_right 0 0 1 8 (152751990878627) false = box17503_14_gram300_left := by decide +kernel

def box17503_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram172_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram300_right : Option (Grid 11) := box17503_14_gram300_rightRows.map Grid.ofRows
theorem box17503_14_gram300_right_eq : splitChild? row17503Orientation.signs box17503_14_gram172_right 0 0 1 8 (152751990878627) true = box17503_14_gram300_right := by decide +kernel

theorem box17503_14_gram301_run : box17503_14_gram300_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram300_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram300_left

def box17503_14_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram300_left 0 0 1 10 (77382656350752) false).map Grid.toRows)
def box17503_14_gram301_left : Option (Grid 11) := box17503_14_gram301_leftRows.map Grid.ofRows
theorem box17503_14_gram301_left_eq : splitChild? row17503Orientation.signs box17503_14_gram300_left 0 0 1 10 (77382656350752) false = box17503_14_gram301_left := by decide +kernel

def box17503_14_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram300_left 0 0 1 10 (77382656350752) true).map Grid.toRows)
def box17503_14_gram301_right : Option (Grid 11) := box17503_14_gram301_rightRows.map Grid.ofRows
theorem box17503_14_gram301_right_eq : splitChild? row17503Orientation.signs box17503_14_gram300_left 0 0 1 10 (77382656350752) true = box17503_14_gram301_right := by decide +kernel

def box17503_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram300_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram352_run0 : Option (Grid 11) := box17503_14_gram352_run0Rows.map Grid.ofRows
theorem box17503_14_gram352_run0_eq : (box17503_14_gram300_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram352_run0 := by decide +kernel

theorem box17503_14_gram352_run : box17503_14_gram300_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram352_run0 :=
  box17503_14_gram352_run0_eq

def box17503_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
def box17503_14_gram352_left : Option (Grid 11) := box17503_14_gram352_leftRows.map Grid.ofRows
theorem box17503_14_gram352_left_eq : splitChild? row17503Orientation.signs box17503_14_gram352_run0 0 0 1 10 (77382656350752) false = box17503_14_gram352_left := by decide +kernel

def box17503_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
def box17503_14_gram352_right : Option (Grid 11) := box17503_14_gram352_rightRows.map Grid.ofRows
theorem box17503_14_gram352_right_eq : splitChild? row17503Orientation.signs box17503_14_gram352_run0 0 0 1 10 (77382656350752) true = box17503_14_gram352_right := by decide +kernel

theorem box17503_14_gram353_run : box17503_14_gram352_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram352_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram352_left

def box17503_14_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram353_left : Option (Grid 11) := box17503_14_gram353_leftRows.map Grid.ofRows
theorem box17503_14_gram353_left_eq : splitChild? row17503Orientation.signs box17503_14_gram352_left 0 0 8 10 (-126695877778564) false = box17503_14_gram353_left := by decide +kernel

def box17503_14_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram353_right : Option (Grid 11) := box17503_14_gram353_rightRows.map Grid.ofRows
theorem box17503_14_gram353_right_eq : splitChild? row17503Orientation.signs box17503_14_gram352_left 0 0 8 10 (-126695877778564) true = box17503_14_gram353_right := by decide +kernel

theorem box17503_14_gram414_run : box17503_14_gram352_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram352_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram352_right

def box17503_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_right 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram414_left : Option (Grid 11) := box17503_14_gram414_leftRows.map Grid.ofRows
theorem box17503_14_gram414_left_eq : splitChild? row17503Orientation.signs box17503_14_gram352_right 0 0 8 10 (-126695877778564) false = box17503_14_gram414_left := by decide +kernel

def box17503_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram352_right 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram414_right : Option (Grid 11) := box17503_14_gram414_rightRows.map Grid.ofRows
theorem box17503_14_gram414_right_eq : splitChild? row17503Orientation.signs box17503_14_gram352_right 0 0 8 10 (-126695877778564) true = box17503_14_gram414_right := by decide +kernel

def box17503_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram414_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_14_gram415_run0 : Option (Grid 11) := box17503_14_gram415_run0Rows.map Grid.ofRows
theorem box17503_14_gram415_run0_eq : (box17503_14_gram414_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram415_run0 := by decide +kernel

theorem box17503_14_gram415_run : box17503_14_gram414_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram415_run0 :=
  box17503_14_gram415_run0_eq

def box17503_14_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram415_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram415_left : Option (Grid 11) := box17503_14_gram415_leftRows.map Grid.ofRows
theorem box17503_14_gram415_left_eq : splitChild? row17503Orientation.signs box17503_14_gram415_run0 0 0 1 8 (176708850399454) false = box17503_14_gram415_left := by decide +kernel

def box17503_14_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram415_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram415_right : Option (Grid 11) := box17503_14_gram415_rightRows.map Grid.ofRows
theorem box17503_14_gram415_right_eq : splitChild? row17503Orientation.signs box17503_14_gram415_run0 0 0 1 8 (176708850399454) true = box17503_14_gram415_right := by decide +kernel

theorem box17503_14_gram454_run : box17503_14_gram414_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram414_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram414_right

def box17503_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram414_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram454_left : Option (Grid 11) := box17503_14_gram454_leftRows.map Grid.ofRows
theorem box17503_14_gram454_left_eq : splitChild? row17503Orientation.signs box17503_14_gram414_right 0 0 1 8 (176708850399454) false = box17503_14_gram454_left := by decide +kernel

def box17503_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram414_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram454_right : Option (Grid 11) := box17503_14_gram454_rightRows.map Grid.ofRows
theorem box17503_14_gram454_right_eq : splitChild? row17503Orientation.signs box17503_14_gram414_right 0 0 1 8 (176708850399454) true = box17503_14_gram454_right := by decide +kernel

def box17503_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram454_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram476_run0 : Option (Grid 11) := box17503_14_gram476_run0Rows.map Grid.ofRows
theorem box17503_14_gram476_run0_eq : (box17503_14_gram454_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram476_run0 := by decide +kernel

theorem box17503_14_gram476_run : box17503_14_gram454_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram476_run0 :=
  box17503_14_gram476_run0_eq

def box17503_14_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram476_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
def box17503_14_gram476_left : Option (Grid 11) := box17503_14_gram476_leftRows.map Grid.ofRows
theorem box17503_14_gram476_left_eq : splitChild? row17503Orientation.signs box17503_14_gram476_run0 0 0 1 10 (89710961707705) false = box17503_14_gram476_left := by decide +kernel

def box17503_14_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram476_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
def box17503_14_gram476_right : Option (Grid 11) := box17503_14_gram476_rightRows.map Grid.ofRows
theorem box17503_14_gram476_right_eq : splitChild? row17503Orientation.signs box17503_14_gram476_run0 0 0 1 10 (89710961707705) true = box17503_14_gram476_right := by decide +kernel

def box17503_14_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram476_right.bind (run row17503Orientation.signs 5 0x90414031438191a451a4))).map Grid.toRows)
def box17503_14_gram496_run0 : Option (Grid 11) := box17503_14_gram496_run0Rows.map Grid.ofRows
theorem box17503_14_gram496_run0_eq : (box17503_14_gram476_right.bind (run row17503Orientation.signs 5 0x90414031438191a451a4)) = box17503_14_gram496_run0 := by decide +kernel

theorem box17503_14_gram496_run : box17503_14_gram476_right.bind (run row17503Orientation.signs 5 0x90414031438191a451a4) = box17503_14_gram496_run0 :=
  box17503_14_gram496_run0_eq

def box17503_14_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram496_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
def box17503_14_gram496_left : Option (Grid 11) := box17503_14_gram496_leftRows.map Grid.ofRows
theorem box17503_14_gram496_left_eq : splitChild? row17503Orientation.signs box17503_14_gram496_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram496_left := by decide +kernel

def box17503_14_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram496_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
def box17503_14_gram496_right : Option (Grid 11) := box17503_14_gram496_rightRows.map Grid.ofRows
theorem box17503_14_gram496_right_eq : splitChild? row17503Orientation.signs box17503_14_gram496_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram496_right := by decide +kernel

theorem box17503_14_gram519_run : box17503_14_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1_right

def box17503_14_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1_right 0 0 1 8 (104838271836973) false).map Grid.toRows)
def box17503_14_gram519_left : Option (Grid 11) := box17503_14_gram519_leftRows.map Grid.ofRows
theorem box17503_14_gram519_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1_right 0 0 1 8 (104838271836973) false = box17503_14_gram519_left := by decide +kernel

def box17503_14_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1_right 0 0 1 8 (104838271836973) true).map Grid.toRows)
def box17503_14_gram519_right : Option (Grid 11) := box17503_14_gram519_rightRows.map Grid.ofRows
theorem box17503_14_gram519_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1_right 0 0 1 8 (104838271836973) true = box17503_14_gram519_right := by decide +kernel

theorem box17503_14_gram527_run : box17503_14_gram519_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram519_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram519_right

def box17503_14_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram519_right 0 0 1 10 (52726045636846) false).map Grid.toRows)
def box17503_14_gram527_left : Option (Grid 11) := box17503_14_gram527_leftRows.map Grid.ofRows
theorem box17503_14_gram527_left_eq : splitChild? row17503Orientation.signs box17503_14_gram519_right 0 0 1 10 (52726045636846) false = box17503_14_gram527_left := by decide +kernel

def box17503_14_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram519_right 0 0 1 10 (52726045636846) true).map Grid.toRows)
def box17503_14_gram527_right : Option (Grid 11) := box17503_14_gram527_rightRows.map Grid.ofRows
theorem box17503_14_gram527_right_eq : splitChild? row17503Orientation.signs box17503_14_gram519_right 0 0 1 10 (52726045636846) true = box17503_14_gram527_right := by decide +kernel

theorem box17503_14_gram551_run : box17503_14_gram527_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram527_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram527_right

def box17503_14_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram527_right 0 0 8 10 (-52726045636846) false).map Grid.toRows)
def box17503_14_gram551_left : Option (Grid 11) := box17503_14_gram551_leftRows.map Grid.ofRows
theorem box17503_14_gram551_left_eq : splitChild? row17503Orientation.signs box17503_14_gram527_right 0 0 8 10 (-52726045636846) false = box17503_14_gram551_left := by decide +kernel

def box17503_14_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram527_right 0 0 8 10 (-52726045636846) true).map Grid.toRows)
def box17503_14_gram551_right : Option (Grid 11) := box17503_14_gram551_rightRows.map Grid.ofRows
theorem box17503_14_gram551_right_eq : splitChild? row17503Orientation.signs box17503_14_gram527_right 0 0 8 10 (-52726045636846) true = box17503_14_gram551_right := by decide +kernel

theorem box17503_14_gram552_run : box17503_14_gram551_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram551_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram551_left

def box17503_14_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram551_left 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram552_left : Option (Grid 11) := box17503_14_gram552_leftRows.map Grid.ofRows
theorem box17503_14_gram552_left_eq : splitChild? row17503Orientation.signs box17503_14_gram551_left 0 0 1 8 (152751990878627) false = box17503_14_gram552_left := by decide +kernel

def box17503_14_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram551_left 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram552_right : Option (Grid 11) := box17503_14_gram552_rightRows.map Grid.ofRows
theorem box17503_14_gram552_right_eq : splitChild? row17503Orientation.signs box17503_14_gram551_left 0 0 1 8 (152751990878627) true = box17503_14_gram552_right := by decide +kernel

def box17503_14_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram552_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram576_run0 : Option (Grid 11) := box17503_14_gram576_run0Rows.map Grid.ofRows
theorem box17503_14_gram576_run0_eq : (box17503_14_gram552_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram576_run0 := by decide +kernel

theorem box17503_14_gram576_run : box17503_14_gram552_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram576_run0 :=
  box17503_14_gram576_run0_eq

def box17503_14_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram576_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
def box17503_14_gram576_left : Option (Grid 11) := box17503_14_gram576_leftRows.map Grid.ofRows
theorem box17503_14_gram576_left_eq : splitChild? row17503Orientation.signs box17503_14_gram576_run0 0 0 1 10 (77382656350752) false = box17503_14_gram576_left := by decide +kernel

def box17503_14_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram576_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
def box17503_14_gram576_right : Option (Grid 11) := box17503_14_gram576_rightRows.map Grid.ofRows
theorem box17503_14_gram576_right_eq : splitChild? row17503Orientation.signs box17503_14_gram576_run0 0 0 1 10 (77382656350752) true = box17503_14_gram576_right := by decide +kernel

def box17503_14_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram576_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_14_gram614_run0 : Option (Grid 11) := box17503_14_gram614_run0Rows.map Grid.ofRows
theorem box17503_14_gram614_run0_eq : (box17503_14_gram576_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_14_gram614_run0 := by decide +kernel

theorem box17503_14_gram614_run : box17503_14_gram576_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_14_gram614_run0 :=
  box17503_14_gram614_run0_eq

def box17503_14_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram614_left : Option (Grid 11) := box17503_14_gram614_leftRows.map Grid.ofRows
theorem box17503_14_gram614_left_eq : splitChild? row17503Orientation.signs box17503_14_gram614_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram614_left := by decide +kernel

def box17503_14_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram614_right : Option (Grid 11) := box17503_14_gram614_rightRows.map Grid.ofRows
theorem box17503_14_gram614_right_eq : splitChild? row17503Orientation.signs box17503_14_gram614_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram614_right := by decide +kernel

theorem box17503_14_gram615_run : box17503_14_gram614_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram614_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram614_left

def box17503_14_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram615_left : Option (Grid 11) := box17503_14_gram615_leftRows.map Grid.ofRows
theorem box17503_14_gram615_left_eq : splitChild? row17503Orientation.signs box17503_14_gram614_left 0 0 1 8 (176708850399454) false = box17503_14_gram615_left := by decide +kernel

def box17503_14_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram614_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram615_right : Option (Grid 11) := box17503_14_gram615_rightRows.map Grid.ofRows
theorem box17503_14_gram615_right_eq : splitChild? row17503Orientation.signs box17503_14_gram614_left 0 0 1 8 (176708850399454) true = box17503_14_gram615_right := by decide +kernel

def box17503_14_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram615_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram631_run0 : Option (Grid 11) := box17503_14_gram631_run0Rows.map Grid.ofRows
theorem box17503_14_gram631_run0_eq : (box17503_14_gram615_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram631_run0 := by decide +kernel

theorem box17503_14_gram631_run : box17503_14_gram615_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram631_run0 :=
  box17503_14_gram631_run0_eq

def box17503_14_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram631_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
def box17503_14_gram631_left : Option (Grid 11) := box17503_14_gram631_leftRows.map Grid.ofRows
theorem box17503_14_gram631_left_eq : splitChild? row17503Orientation.signs box17503_14_gram631_run0 0 0 1 10 (89710961707705) false = box17503_14_gram631_left := by decide +kernel

def box17503_14_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram631_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
def box17503_14_gram631_right : Option (Grid 11) := box17503_14_gram631_rightRows.map Grid.ofRows
theorem box17503_14_gram631_right_eq : splitChild? row17503Orientation.signs box17503_14_gram631_run0 0 0 1 10 (89710961707705) true = box17503_14_gram631_right := by decide +kernel

theorem box17503_14_gram699_run : box17503_14_gram551_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram551_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram551_right

def box17503_14_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram551_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram699_left : Option (Grid 11) := box17503_14_gram699_leftRows.map Grid.ofRows
theorem box17503_14_gram699_left_eq : splitChild? row17503Orientation.signs box17503_14_gram551_right 0 0 1 8 (152751990878627) false = box17503_14_gram699_left := by decide +kernel

def box17503_14_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram551_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram699_right : Option (Grid 11) := box17503_14_gram699_rightRows.map Grid.ofRows
theorem box17503_14_gram699_right_eq : splitChild? row17503Orientation.signs box17503_14_gram551_right 0 0 1 8 (152751990878627) true = box17503_14_gram699_right := by decide +kernel

def box17503_14_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram699_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram707_run0 : Option (Grid 11) := box17503_14_gram707_run0Rows.map Grid.ofRows
theorem box17503_14_gram707_run0_eq : (box17503_14_gram699_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram707_run0 := by decide +kernel

theorem box17503_14_gram707_run : box17503_14_gram699_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram707_run0 :=
  box17503_14_gram707_run0_eq

def box17503_14_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram707_run0 0 0 1 10 (77382656350752) false).map Grid.toRows)
def box17503_14_gram707_left : Option (Grid 11) := box17503_14_gram707_leftRows.map Grid.ofRows
theorem box17503_14_gram707_left_eq : splitChild? row17503Orientation.signs box17503_14_gram707_run0 0 0 1 10 (77382656350752) false = box17503_14_gram707_left := by decide +kernel

def box17503_14_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram707_run0 0 0 1 10 (77382656350752) true).map Grid.toRows)
def box17503_14_gram707_right : Option (Grid 11) := box17503_14_gram707_rightRows.map Grid.ofRows
theorem box17503_14_gram707_right_eq : splitChild? row17503Orientation.signs box17503_14_gram707_run0 0 0 1 10 (77382656350752) true = box17503_14_gram707_right := by decide +kernel

def box17503_14_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram707_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_14_gram713_run0 : Option (Grid 11) := box17503_14_gram713_run0Rows.map Grid.ofRows
theorem box17503_14_gram713_run0_eq : (box17503_14_gram707_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_14_gram713_run0 := by decide +kernel

theorem box17503_14_gram713_run : box17503_14_gram707_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_14_gram713_run0 :=
  box17503_14_gram713_run0_eq

def box17503_14_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram713_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram713_left : Option (Grid 11) := box17503_14_gram713_leftRows.map Grid.ofRows
theorem box17503_14_gram713_left_eq : splitChild? row17503Orientation.signs box17503_14_gram713_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram713_left := by decide +kernel

def box17503_14_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram713_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram713_right : Option (Grid 11) := box17503_14_gram713_rightRows.map Grid.ofRows
theorem box17503_14_gram713_right_eq : splitChild? row17503Orientation.signs box17503_14_gram713_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram713_right := by decide +kernel

def box17503_14_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_14_gram752_run0 : Option (Grid 11) := box17503_14_gram752_run0Rows.map Grid.ofRows
theorem box17503_14_gram752_run0_eq : (box17503_14_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_14_gram752_run0 := by decide +kernel

theorem box17503_14_gram752_run : box17503_14_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_14_gram752_run0 :=
  box17503_14_gram752_run0_eq

def box17503_14_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram752_run0 0 0 8 10 (-102039267064658) false).map Grid.toRows)
def box17503_14_gram752_left : Option (Grid 11) := box17503_14_gram752_leftRows.map Grid.ofRows
theorem box17503_14_gram752_left_eq : splitChild? row17503Orientation.signs box17503_14_gram752_run0 0 0 8 10 (-102039267064658) false = box17503_14_gram752_left := by decide +kernel

def box17503_14_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram752_run0 0 0 8 10 (-102039267064658) true).map Grid.toRows)
def box17503_14_gram752_right : Option (Grid 11) := box17503_14_gram752_rightRows.map Grid.ofRows
theorem box17503_14_gram752_right_eq : splitChild? row17503Orientation.signs box17503_14_gram752_run0 0 0 8 10 (-102039267064658) true = box17503_14_gram752_right := by decide +kernel

def box17503_14_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram752_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_14_gram753_run0 : Option (Grid 11) := box17503_14_gram753_run0Rows.map Grid.ofRows
theorem box17503_14_gram753_run0_eq : (box17503_14_gram752_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_14_gram753_run0 := by decide +kernel

theorem box17503_14_gram753_run : box17503_14_gram752_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_14_gram753_run0 :=
  box17503_14_gram753_run0_eq

def box17503_14_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_run0 0 0 1 8 (104838271836973) false).map Grid.toRows)
def box17503_14_gram753_left : Option (Grid 11) := box17503_14_gram753_leftRows.map Grid.ofRows
theorem box17503_14_gram753_left_eq : splitChild? row17503Orientation.signs box17503_14_gram753_run0 0 0 1 8 (104838271836973) false = box17503_14_gram753_left := by decide +kernel

def box17503_14_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_run0 0 0 1 8 (104838271836973) true).map Grid.toRows)
def box17503_14_gram753_right : Option (Grid 11) := box17503_14_gram753_rightRows.map Grid.ofRows
theorem box17503_14_gram753_right_eq : splitChild? row17503Orientation.signs box17503_14_gram753_run0 0 0 1 8 (104838271836973) true = box17503_14_gram753_right := by decide +kernel

theorem box17503_14_gram754_run : box17503_14_gram753_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram753_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram753_left

def box17503_14_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_left 0 0 1 10 (151352488492470) false).map Grid.toRows)
def box17503_14_gram754_left : Option (Grid 11) := box17503_14_gram754_leftRows.map Grid.ofRows
theorem box17503_14_gram754_left_eq : splitChild? row17503Orientation.signs box17503_14_gram753_left 0 0 1 10 (151352488492470) false = box17503_14_gram754_left := by decide +kernel

def box17503_14_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_left 0 0 1 10 (151352488492470) true).map Grid.toRows)
def box17503_14_gram754_right : Option (Grid 11) := box17503_14_gram754_rightRows.map Grid.ofRows
theorem box17503_14_gram754_right_eq : splitChild? row17503Orientation.signs box17503_14_gram753_left 0 0 1 10 (151352488492470) true = box17503_14_gram754_right := by decide +kernel

theorem box17503_14_gram755_run : box17503_14_gram754_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram754_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram754_left

def box17503_14_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram754_left 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram755_left : Option (Grid 11) := box17503_14_gram755_leftRows.map Grid.ofRows
theorem box17503_14_gram755_left_eq : splitChild? row17503Orientation.signs box17503_14_gram754_left 0 0 8 10 (-151352488492470) false = box17503_14_gram755_left := by decide +kernel

def box17503_14_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram754_left 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram755_right : Option (Grid 11) := box17503_14_gram755_rightRows.map Grid.ofRows
theorem box17503_14_gram755_right_eq : splitChild? row17503Orientation.signs box17503_14_gram754_left 0 0 8 10 (-151352488492470) true = box17503_14_gram755_right := by decide +kernel

theorem box17503_14_gram785_run : box17503_14_gram755_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram755_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram755_right

def box17503_14_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram755_right 0 0 1 8 (56924552795319) false).map Grid.toRows)
def box17503_14_gram785_left : Option (Grid 11) := box17503_14_gram785_leftRows.map Grid.ofRows
theorem box17503_14_gram785_left_eq : splitChild? row17503Orientation.signs box17503_14_gram755_right 0 0 1 8 (56924552795319) false = box17503_14_gram785_left := by decide +kernel

def box17503_14_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram755_right 0 0 1 8 (56924552795319) true).map Grid.toRows)
def box17503_14_gram785_right : Option (Grid 11) := box17503_14_gram785_rightRows.map Grid.ofRows
theorem box17503_14_gram785_right_eq : splitChild? row17503Orientation.signs box17503_14_gram755_right 0 0 1 8 (56924552795319) true = box17503_14_gram785_right := by decide +kernel

def box17503_14_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram754_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_14_gram842_run0 : Option (Grid 11) := box17503_14_gram842_run0Rows.map Grid.ofRows
theorem box17503_14_gram842_run0_eq : (box17503_14_gram754_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram842_run0 := by decide +kernel

theorem box17503_14_gram842_run : box17503_14_gram754_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram842_run0 :=
  box17503_14_gram842_run0_eq

def box17503_14_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram842_run0 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram842_left : Option (Grid 11) := box17503_14_gram842_leftRows.map Grid.ofRows
theorem box17503_14_gram842_left_eq : splitChild? row17503Orientation.signs box17503_14_gram842_run0 0 0 8 10 (-151352488492470) false = box17503_14_gram842_left := by decide +kernel

def box17503_14_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram842_run0 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram842_right : Option (Grid 11) := box17503_14_gram842_rightRows.map Grid.ofRows
theorem box17503_14_gram842_right_eq : splitChild? row17503Orientation.signs box17503_14_gram842_run0 0 0 8 10 (-151352488492470) true = box17503_14_gram842_right := by decide +kernel

theorem box17503_14_gram858_run : box17503_14_gram842_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram842_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram842_right

def box17503_14_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram842_right 0 0 1 8 (56924552795319) false).map Grid.toRows)
def box17503_14_gram858_left : Option (Grid 11) := box17503_14_gram858_leftRows.map Grid.ofRows
theorem box17503_14_gram858_left_eq : splitChild? row17503Orientation.signs box17503_14_gram842_right 0 0 1 8 (56924552795319) false = box17503_14_gram858_left := by decide +kernel

def box17503_14_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram842_right 0 0 1 8 (56924552795319) true).map Grid.toRows)
def box17503_14_gram858_right : Option (Grid 11) := box17503_14_gram858_rightRows.map Grid.ofRows
theorem box17503_14_gram858_right_eq : splitChild? row17503Orientation.signs box17503_14_gram842_right 0 0 1 8 (56924552795319) true = box17503_14_gram858_right := by decide +kernel

theorem box17503_14_gram870_run : box17503_14_gram858_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram858_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram858_right

def box17503_14_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram858_right 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram870_left : Option (Grid 11) := box17503_14_gram870_leftRows.map Grid.ofRows
theorem box17503_14_gram870_left_eq : splitChild? row17503Orientation.signs box17503_14_gram858_right 0 0 1 10 (176009099206376) false = box17503_14_gram870_left := by decide +kernel

def box17503_14_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram858_right 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram870_right : Option (Grid 11) := box17503_14_gram870_rightRows.map Grid.ofRows
theorem box17503_14_gram870_right_eq : splitChild? row17503Orientation.signs box17503_14_gram858_right 0 0 1 10 (176009099206376) true = box17503_14_gram870_right := by decide +kernel

theorem box17503_14_gram927_run : box17503_14_gram753_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram753_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram753_right

def box17503_14_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_right 0 0 1 10 (151352488492470) false).map Grid.toRows)
def box17503_14_gram927_left : Option (Grid 11) := box17503_14_gram927_leftRows.map Grid.ofRows
theorem box17503_14_gram927_left_eq : splitChild? row17503Orientation.signs box17503_14_gram753_right 0 0 1 10 (151352488492470) false = box17503_14_gram927_left := by decide +kernel

def box17503_14_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram753_right 0 0 1 10 (151352488492470) true).map Grid.toRows)
def box17503_14_gram927_right : Option (Grid 11) := box17503_14_gram927_rightRows.map Grid.ofRows
theorem box17503_14_gram927_right_eq : splitChild? row17503Orientation.signs box17503_14_gram753_right 0 0 1 10 (151352488492470) true = box17503_14_gram927_right := by decide +kernel

theorem box17503_14_gram928_run : box17503_14_gram927_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram927_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram927_left

def box17503_14_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram927_left 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram928_left : Option (Grid 11) := box17503_14_gram928_leftRows.map Grid.ofRows
theorem box17503_14_gram928_left_eq : splitChild? row17503Orientation.signs box17503_14_gram927_left 0 0 8 10 (-151352488492470) false = box17503_14_gram928_left := by decide +kernel

def box17503_14_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram927_left 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram928_right : Option (Grid 11) := box17503_14_gram928_rightRows.map Grid.ofRows
theorem box17503_14_gram928_right_eq : splitChild? row17503Orientation.signs box17503_14_gram927_left 0 0 8 10 (-151352488492470) true = box17503_14_gram928_right := by decide +kernel

def box17503_14_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram928_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_14_gram929_run0 : Option (Grid 11) := box17503_14_gram929_run0Rows.map Grid.ofRows
theorem box17503_14_gram929_run0_eq : (box17503_14_gram928_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5)) = box17503_14_gram929_run0 := by decide +kernel

def box17503_14_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram929_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_14_gram929_run8 : Option (Grid 11) := box17503_14_gram929_run8Rows.map Grid.ofRows
theorem box17503_14_gram929_run8_eq : (box17503_14_gram929_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_14_gram929_run8 := by decide +kernel

theorem box17503_14_gram929_run : box17503_14_gram928_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28582a5) = box17503_14_gram929_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28582a5 box17503_14_gram929_run0_eq (box17503_14_gram929_run8_eq)

def box17503_14_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram929_run8 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram929_left : Option (Grid 11) := box17503_14_gram929_leftRows.map Grid.ofRows
theorem box17503_14_gram929_left_eq : splitChild? row17503Orientation.signs box17503_14_gram929_run8 0 0 1 8 (152751990878627) false = box17503_14_gram929_left := by decide +kernel

def box17503_14_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram929_run8 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram929_right : Option (Grid 11) := box17503_14_gram929_rightRows.map Grid.ofRows
theorem box17503_14_gram929_right_eq : splitChild? row17503Orientation.signs box17503_14_gram929_run8 0 0 1 8 (152751990878627) true = box17503_14_gram929_right := by decide +kernel

theorem box17503_14_gram930_run : box17503_14_gram929_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram929_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram929_left

def box17503_14_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram929_left 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram930_left : Option (Grid 11) := box17503_14_gram930_leftRows.map Grid.ofRows
theorem box17503_14_gram930_left_eq : splitChild? row17503Orientation.signs box17503_14_gram929_left 0 0 1 10 (126695877778564) false = box17503_14_gram930_left := by decide +kernel

def box17503_14_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram929_left 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram930_right : Option (Grid 11) := box17503_14_gram930_rightRows.map Grid.ofRows
theorem box17503_14_gram930_right_eq : splitChild? row17503Orientation.signs box17503_14_gram929_left 0 0 1 10 (126695877778564) true = box17503_14_gram930_right := by decide +kernel

theorem box17503_14_gram982_run : box17503_14_gram928_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram928_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram928_right

def box17503_14_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram928_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram982_left : Option (Grid 11) := box17503_14_gram982_leftRows.map Grid.ofRows
theorem box17503_14_gram982_left_eq : splitChild? row17503Orientation.signs box17503_14_gram928_right 0 0 1 8 (152751990878627) false = box17503_14_gram982_left := by decide +kernel

def box17503_14_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram928_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram982_right : Option (Grid 11) := box17503_14_gram982_rightRows.map Grid.ofRows
theorem box17503_14_gram982_right_eq : splitChild? row17503Orientation.signs box17503_14_gram928_right 0 0 1 8 (152751990878627) true = box17503_14_gram982_right := by decide +kernel

theorem box17503_14_gram983_run : box17503_14_gram982_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram982_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram982_left

def box17503_14_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram982_left 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram983_left : Option (Grid 11) := box17503_14_gram983_leftRows.map Grid.ofRows
theorem box17503_14_gram983_left_eq : splitChild? row17503Orientation.signs box17503_14_gram982_left 0 0 1 10 (126695877778564) false = box17503_14_gram983_left := by decide +kernel

def box17503_14_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram982_left 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram983_right : Option (Grid 11) := box17503_14_gram983_rightRows.map Grid.ofRows
theorem box17503_14_gram983_right_eq : splitChild? row17503Orientation.signs box17503_14_gram982_left 0 0 1 10 (126695877778564) true = box17503_14_gram983_right := by decide +kernel

theorem box17503_14_gram984_run : box17503_14_gram983_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram983_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram983_left

def box17503_14_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram983_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram984_left : Option (Grid 11) := box17503_14_gram984_leftRows.map Grid.ofRows
theorem box17503_14_gram984_left_eq : splitChild? row17503Orientation.signs box17503_14_gram983_left 0 0 8 10 (-126695877778564) false = box17503_14_gram984_left := by decide +kernel

def box17503_14_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram983_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram984_right : Option (Grid 11) := box17503_14_gram984_rightRows.map Grid.ofRows
theorem box17503_14_gram984_right_eq : splitChild? row17503Orientation.signs box17503_14_gram983_left 0 0 8 10 (-126695877778564) true = box17503_14_gram984_right := by decide +kernel

def box17503_14_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram984_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1))).map Grid.toRows)
def box17503_14_gram985_run0 : Option (Grid 11) := box17503_14_gram985_run0Rows.map Grid.ofRows
theorem box17503_14_gram985_run0_eq : (box17503_14_gram984_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1)) = box17503_14_gram985_run0 := by decide +kernel

theorem box17503_14_gram985_run : box17503_14_gram984_left.bind (run row17503Orientation.signs 3 0x82a5a28584a1) = box17503_14_gram985_run0 :=
  box17503_14_gram985_run0_eq

def box17503_14_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram985_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
def box17503_14_gram985_left : Option (Grid 11) := box17503_14_gram985_leftRows.map Grid.ofRows
theorem box17503_14_gram985_left_eq : splitChild? row17503Orientation.signs box17503_14_gram985_run0 0 0 1 8 (128795131357800) false = box17503_14_gram985_left := by decide +kernel

def box17503_14_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram985_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
def box17503_14_gram985_right : Option (Grid 11) := box17503_14_gram985_rightRows.map Grid.ofRows
theorem box17503_14_gram985_right_eq : splitChild? row17503Orientation.signs box17503_14_gram985_run0 0 0 1 8 (128795131357800) true = box17503_14_gram985_right := by decide +kernel

def box17503_14_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram983_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_14_gram1047_run0 : Option (Grid 11) := box17503_14_gram1047_run0Rows.map Grid.ofRows
theorem box17503_14_gram1047_run0_eq : (box17503_14_gram983_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram1047_run0 := by decide +kernel

theorem box17503_14_gram1047_run : box17503_14_gram983_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram1047_run0 :=
  box17503_14_gram1047_run0_eq

def box17503_14_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1047_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram1047_left : Option (Grid 11) := box17503_14_gram1047_leftRows.map Grid.ofRows
theorem box17503_14_gram1047_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1047_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram1047_left := by decide +kernel

def box17503_14_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1047_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram1047_right : Option (Grid 11) := box17503_14_gram1047_rightRows.map Grid.ofRows
theorem box17503_14_gram1047_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1047_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram1047_right := by decide +kernel

theorem box17503_14_gram1079_run : box17503_14_gram1047_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1047_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1047_right

def box17503_14_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1047_right 0 0 1 8 (128795131357800) false).map Grid.toRows)
def box17503_14_gram1079_left : Option (Grid 11) := box17503_14_gram1079_leftRows.map Grid.ofRows
theorem box17503_14_gram1079_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1047_right 0 0 1 8 (128795131357800) false = box17503_14_gram1079_left := by decide +kernel

def box17503_14_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1047_right 0 0 1 8 (128795131357800) true).map Grid.toRows)
def box17503_14_gram1079_right : Option (Grid 11) := box17503_14_gram1079_rightRows.map Grid.ofRows
theorem box17503_14_gram1079_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1047_right 0 0 1 8 (128795131357800) true = box17503_14_gram1079_right := by decide +kernel

def box17503_14_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram982_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram1120_run0 : Option (Grid 11) := box17503_14_gram1120_run0Rows.map Grid.ofRows
theorem box17503_14_gram1120_run0_eq : (box17503_14_gram982_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram1120_run0 := by decide +kernel

theorem box17503_14_gram1120_run : box17503_14_gram982_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram1120_run0 :=
  box17503_14_gram1120_run0_eq

def box17503_14_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1120_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram1120_left : Option (Grid 11) := box17503_14_gram1120_leftRows.map Grid.ofRows
theorem box17503_14_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1120_run0 0 0 1 10 (126695877778564) false = box17503_14_gram1120_left := by decide +kernel

def box17503_14_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1120_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram1120_right : Option (Grid 11) := box17503_14_gram1120_rightRows.map Grid.ofRows
theorem box17503_14_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1120_run0 0 0 1 10 (126695877778564) true = box17503_14_gram1120_right := by decide +kernel

theorem box17503_14_gram1121_run : box17503_14_gram1120_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1120_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1120_left

def box17503_14_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1120_left 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram1121_left : Option (Grid 11) := box17503_14_gram1121_leftRows.map Grid.ofRows
theorem box17503_14_gram1121_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1120_left 0 0 8 10 (-126695877778564) false = box17503_14_gram1121_left := by decide +kernel

def box17503_14_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1120_left 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram1121_right : Option (Grid 11) := box17503_14_gram1121_rightRows.map Grid.ofRows
theorem box17503_14_gram1121_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1120_left 0 0 8 10 (-126695877778564) true = box17503_14_gram1121_right := by decide +kernel

theorem box17503_14_gram1143_run : box17503_14_gram1121_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1121_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1121_right

def box17503_14_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1121_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1143_left : Option (Grid 11) := box17503_14_gram1143_leftRows.map Grid.ofRows
theorem box17503_14_gram1143_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1121_right 0 0 1 8 (176708850399454) false = box17503_14_gram1143_left := by decide +kernel

def box17503_14_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1121_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1143_right : Option (Grid 11) := box17503_14_gram1143_rightRows.map Grid.ofRows
theorem box17503_14_gram1143_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1121_right 0 0 1 8 (176708850399454) true = box17503_14_gram1143_right := by decide +kernel

theorem box17503_14_gram1144_run : box17503_14_gram1143_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1143_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1143_left

def box17503_14_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1143_left 0 0 1 10 (114367572421611) false).map Grid.toRows)
def box17503_14_gram1144_left : Option (Grid 11) := box17503_14_gram1144_leftRows.map Grid.ofRows
theorem box17503_14_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1143_left 0 0 1 10 (114367572421611) false = box17503_14_gram1144_left := by decide +kernel

def box17503_14_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1143_left 0 0 1 10 (114367572421611) true).map Grid.toRows)
def box17503_14_gram1144_right : Option (Grid 11) := box17503_14_gram1144_rightRows.map Grid.ofRows
theorem box17503_14_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1143_left 0 0 1 10 (114367572421611) true = box17503_14_gram1144_right := by decide +kernel

def box17503_14_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1120_right.bind (run row17503Orientation.signs 3 0x91a451a487a1))).map Grid.toRows)
def box17503_14_gram1212_run0 : Option (Grid 11) := box17503_14_gram1212_run0Rows.map Grid.ofRows
theorem box17503_14_gram1212_run0_eq : (box17503_14_gram1120_right.bind (run row17503Orientation.signs 3 0x91a451a487a1)) = box17503_14_gram1212_run0 := by decide +kernel

theorem box17503_14_gram1212_run : box17503_14_gram1120_right.bind (run row17503Orientation.signs 3 0x91a451a487a1) = box17503_14_gram1212_run0 :=
  box17503_14_gram1212_run0_eq

def box17503_14_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1212_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram1212_left : Option (Grid 11) := box17503_14_gram1212_leftRows.map Grid.ofRows
theorem box17503_14_gram1212_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1212_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram1212_left := by decide +kernel

def box17503_14_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1212_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram1212_right : Option (Grid 11) := box17503_14_gram1212_rightRows.map Grid.ofRows
theorem box17503_14_gram1212_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1212_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram1212_right := by decide +kernel

def box17503_14_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram927_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_14_gram1241_run0 : Option (Grid 11) := box17503_14_gram1241_run0Rows.map Grid.ofRows
theorem box17503_14_gram1241_run0_eq : (box17503_14_gram927_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram1241_run0 := by decide +kernel

theorem box17503_14_gram1241_run : box17503_14_gram927_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram1241_run0 :=
  box17503_14_gram1241_run0_eq

def box17503_14_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1241_run0 0 0 8 10 (-151352488492470) false).map Grid.toRows)
def box17503_14_gram1241_left : Option (Grid 11) := box17503_14_gram1241_leftRows.map Grid.ofRows
theorem box17503_14_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1241_run0 0 0 8 10 (-151352488492470) false = box17503_14_gram1241_left := by decide +kernel

def box17503_14_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1241_run0 0 0 8 10 (-151352488492470) true).map Grid.toRows)
def box17503_14_gram1241_right : Option (Grid 11) := box17503_14_gram1241_rightRows.map Grid.ofRows
theorem box17503_14_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1241_run0 0 0 8 10 (-151352488492470) true = box17503_14_gram1241_right := by decide +kernel

theorem box17503_14_gram1243_run : box17503_14_gram1241_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1241_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1241_right

def box17503_14_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1241_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram1243_left : Option (Grid 11) := box17503_14_gram1243_leftRows.map Grid.ofRows
theorem box17503_14_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1241_right 0 0 1 8 (152751990878627) false = box17503_14_gram1243_left := by decide +kernel

def box17503_14_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1241_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram1243_right : Option (Grid 11) := box17503_14_gram1243_rightRows.map Grid.ofRows
theorem box17503_14_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1241_right 0 0 1 8 (152751990878627) true = box17503_14_gram1243_right := by decide +kernel

theorem box17503_14_gram1244_run : box17503_14_gram1243_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1243_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1243_left

def box17503_14_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1243_left 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram1244_left : Option (Grid 11) := box17503_14_gram1244_leftRows.map Grid.ofRows
theorem box17503_14_gram1244_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1243_left 0 0 1 10 (176009099206376) false = box17503_14_gram1244_left := by decide +kernel

def box17503_14_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1243_left 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram1244_right : Option (Grid 11) := box17503_14_gram1244_rightRows.map Grid.ofRows
theorem box17503_14_gram1244_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1243_left 0 0 1 10 (176009099206376) true = box17503_14_gram1244_right := by decide +kernel

def box17503_14_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1244_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_14_gram1245_run0 : Option (Grid 11) := box17503_14_gram1245_run0Rows.map Grid.ofRows
theorem box17503_14_gram1245_run0_eq : (box17503_14_gram1244_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram1245_run0 := by decide +kernel

theorem box17503_14_gram1245_run : box17503_14_gram1244_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram1245_run0 :=
  box17503_14_gram1245_run0_eq

def box17503_14_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1245_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
def box17503_14_gram1245_left : Option (Grid 11) := box17503_14_gram1245_leftRows.map Grid.ofRows
theorem box17503_14_gram1245_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1245_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram1245_left := by decide +kernel

def box17503_14_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1245_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
def box17503_14_gram1245_right : Option (Grid 11) := box17503_14_gram1245_rightRows.map Grid.ofRows
theorem box17503_14_gram1245_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1245_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram1245_right := by decide +kernel

theorem box17503_14_gram1290_run : box17503_14_gram752_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram752_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram752_right

def box17503_14_gram1290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram752_right 0 0 1 8 (104838271836973) false).map Grid.toRows)
def box17503_14_gram1290_left : Option (Grid 11) := box17503_14_gram1290_leftRows.map Grid.ofRows
theorem box17503_14_gram1290_left_eq : splitChild? row17503Orientation.signs box17503_14_gram752_right 0 0 1 8 (104838271836973) false = box17503_14_gram1290_left := by decide +kernel

def box17503_14_gram1290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram752_right 0 0 1 8 (104838271836973) true).map Grid.toRows)
def box17503_14_gram1290_right : Option (Grid 11) := box17503_14_gram1290_rightRows.map Grid.ofRows
theorem box17503_14_gram1290_right_eq : splitChild? row17503Orientation.signs box17503_14_gram752_right 0 0 1 8 (104838271836973) true = box17503_14_gram1290_right := by decide +kernel

theorem box17503_14_gram1291_run : box17503_14_gram1290_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1290_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1290_left

def box17503_14_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1290_left 0 0 1 10 (151352488492470) false).map Grid.toRows)
def box17503_14_gram1291_left : Option (Grid 11) := box17503_14_gram1291_leftRows.map Grid.ofRows
theorem box17503_14_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1290_left 0 0 1 10 (151352488492470) false = box17503_14_gram1291_left := by decide +kernel

def box17503_14_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1290_left 0 0 1 10 (151352488492470) true).map Grid.toRows)
def box17503_14_gram1291_right : Option (Grid 11) := box17503_14_gram1291_rightRows.map Grid.ofRows
theorem box17503_14_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1290_left 0 0 1 10 (151352488492470) true = box17503_14_gram1291_right := by decide +kernel

theorem box17503_14_gram1362_run : box17503_14_gram1290_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1290_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1290_right

def box17503_14_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1290_right 0 0 1 10 (151352488492470) false).map Grid.toRows)
def box17503_14_gram1362_left : Option (Grid 11) := box17503_14_gram1362_leftRows.map Grid.ofRows
theorem box17503_14_gram1362_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1290_right 0 0 1 10 (151352488492470) false = box17503_14_gram1362_left := by decide +kernel

def box17503_14_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1290_right 0 0 1 10 (151352488492470) true).map Grid.toRows)
def box17503_14_gram1362_right : Option (Grid 11) := box17503_14_gram1362_rightRows.map Grid.ofRows
theorem box17503_14_gram1362_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1290_right 0 0 1 10 (151352488492470) true = box17503_14_gram1362_right := by decide +kernel

theorem box17503_14_gram1363_run : box17503_14_gram1362_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1362_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1362_left

def box17503_14_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1362_left 0 0 8 10 (-52726045636846) false).map Grid.toRows)
def box17503_14_gram1363_left : Option (Grid 11) := box17503_14_gram1363_leftRows.map Grid.ofRows
theorem box17503_14_gram1363_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1362_left 0 0 8 10 (-52726045636846) false = box17503_14_gram1363_left := by decide +kernel

def box17503_14_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1362_left 0 0 8 10 (-52726045636846) true).map Grid.toRows)
def box17503_14_gram1363_right : Option (Grid 11) := box17503_14_gram1363_rightRows.map Grid.ofRows
theorem box17503_14_gram1363_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1362_left 0 0 8 10 (-52726045636846) true = box17503_14_gram1363_right := by decide +kernel

theorem box17503_14_gram1364_run : box17503_14_gram1363_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1363_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1363_left

def box17503_14_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1363_left 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram1364_left : Option (Grid 11) := box17503_14_gram1364_leftRows.map Grid.ofRows
theorem box17503_14_gram1364_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1363_left 0 0 1 8 (152751990878627) false = box17503_14_gram1364_left := by decide +kernel

def box17503_14_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1363_left 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram1364_right : Option (Grid 11) := box17503_14_gram1364_rightRows.map Grid.ofRows
theorem box17503_14_gram1364_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1363_left 0 0 1 8 (152751990878627) true = box17503_14_gram1364_right := by decide +kernel

def box17503_14_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1364_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
def box17503_14_gram1365_run0 : Option (Grid 11) := box17503_14_gram1365_run0Rows.map Grid.ofRows
theorem box17503_14_gram1365_run0_eq : (box17503_14_gram1364_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_14_gram1365_run0 := by decide +kernel

theorem box17503_14_gram1365_run : box17503_14_gram1364_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_14_gram1365_run0 :=
  box17503_14_gram1365_run0_eq

def box17503_14_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1365_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram1365_left : Option (Grid 11) := box17503_14_gram1365_leftRows.map Grid.ofRows
theorem box17503_14_gram1365_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1365_run0 0 0 1 10 (126695877778564) false = box17503_14_gram1365_left := by decide +kernel

def box17503_14_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1365_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram1365_right : Option (Grid 11) := box17503_14_gram1365_rightRows.map Grid.ofRows
theorem box17503_14_gram1365_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1365_run0 0 0 1 10 (126695877778564) true = box17503_14_gram1365_right := by decide +kernel

def box17503_14_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1365_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_14_gram1401_run0 : Option (Grid 11) := box17503_14_gram1401_run0Rows.map Grid.ofRows
theorem box17503_14_gram1401_run0_eq : (box17503_14_gram1365_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_14_gram1401_run0 := by decide +kernel

theorem box17503_14_gram1401_run : box17503_14_gram1365_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_14_gram1401_run0 :=
  box17503_14_gram1401_run0_eq

def box17503_14_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram1401_left : Option (Grid 11) := box17503_14_gram1401_leftRows.map Grid.ofRows
theorem box17503_14_gram1401_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram1401_left := by decide +kernel

def box17503_14_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1401_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram1401_right : Option (Grid 11) := box17503_14_gram1401_rightRows.map Grid.ofRows
theorem box17503_14_gram1401_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1401_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram1401_right := by decide +kernel

def box17503_14_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1364_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram1448_run0 : Option (Grid 11) := box17503_14_gram1448_run0Rows.map Grid.ofRows
theorem box17503_14_gram1448_run0_eq : (box17503_14_gram1364_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram1448_run0 := by decide +kernel

theorem box17503_14_gram1448_run : box17503_14_gram1364_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram1448_run0 :=
  box17503_14_gram1448_run0_eq

def box17503_14_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1448_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram1448_left : Option (Grid 11) := box17503_14_gram1448_leftRows.map Grid.ofRows
theorem box17503_14_gram1448_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1448_run0 0 0 1 10 (126695877778564) false = box17503_14_gram1448_left := by decide +kernel

def box17503_14_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1448_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram1448_right : Option (Grid 11) := box17503_14_gram1448_rightRows.map Grid.ofRows
theorem box17503_14_gram1448_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1448_run0 0 0 1 10 (126695877778564) true = box17503_14_gram1448_right := by decide +kernel

theorem box17503_14_gram1449_run : box17503_14_gram1448_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1448_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1448_left

def box17503_14_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1448_left 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram1449_left : Option (Grid 11) := box17503_14_gram1449_leftRows.map Grid.ofRows
theorem box17503_14_gram1449_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1448_left 0 0 8 10 (-77382656350752) false = box17503_14_gram1449_left := by decide +kernel

def box17503_14_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1448_left 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram1449_right : Option (Grid 11) := box17503_14_gram1449_rightRows.map Grid.ofRows
theorem box17503_14_gram1449_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1448_left 0 0 8 10 (-77382656350752) true = box17503_14_gram1449_right := by decide +kernel

theorem box17503_14_gram1450_run : box17503_14_gram1449_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1449_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1449_left

def box17503_14_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1449_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1450_left : Option (Grid 11) := box17503_14_gram1450_leftRows.map Grid.ofRows
theorem box17503_14_gram1450_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1449_left 0 0 1 8 (176708850399454) false = box17503_14_gram1450_left := by decide +kernel

def box17503_14_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1449_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1450_right : Option (Grid 11) := box17503_14_gram1450_rightRows.map Grid.ofRows
theorem box17503_14_gram1450_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1449_left 0 0 1 8 (176708850399454) true = box17503_14_gram1450_right := by decide +kernel

def box17503_14_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1450_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_14_gram1482_run0 : Option (Grid 11) := box17503_14_gram1482_run0Rows.map Grid.ofRows
theorem box17503_14_gram1482_run0_eq : (box17503_14_gram1450_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_14_gram1482_run0 := by decide +kernel

theorem box17503_14_gram1482_run : box17503_14_gram1450_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_14_gram1482_run0 :=
  box17503_14_gram1482_run0_eq

def box17503_14_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1482_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
def box17503_14_gram1482_left : Option (Grid 11) := box17503_14_gram1482_leftRows.map Grid.ofRows
theorem box17503_14_gram1482_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1482_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1482_left := by decide +kernel

def box17503_14_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1482_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
def box17503_14_gram1482_right : Option (Grid 11) := box17503_14_gram1482_rightRows.map Grid.ofRows
theorem box17503_14_gram1482_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1482_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1482_right := by decide +kernel

theorem box17503_14_gram1483_run : box17503_14_gram1482_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1482_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1482_left

def box17503_14_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1482_left 0 0 8 10 (-89710961707705) false).map Grid.toRows)
def box17503_14_gram1483_left : Option (Grid 11) := box17503_14_gram1483_leftRows.map Grid.ofRows
theorem box17503_14_gram1483_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1482_left 0 0 8 10 (-89710961707705) false = box17503_14_gram1483_left := by decide +kernel

def box17503_14_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1482_left 0 0 8 10 (-89710961707705) true).map Grid.toRows)
def box17503_14_gram1483_right : Option (Grid 11) := box17503_14_gram1483_rightRows.map Grid.ofRows
theorem box17503_14_gram1483_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1482_left 0 0 8 10 (-89710961707705) true = box17503_14_gram1483_right := by decide +kernel

def box17503_14_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1482_right.bind (run row17503Orientation.signs 3 0x91a451a487a1))).map Grid.toRows)
def box17503_14_gram1522_run0 : Option (Grid 11) := box17503_14_gram1522_run0Rows.map Grid.ofRows
theorem box17503_14_gram1522_run0_eq : (box17503_14_gram1482_right.bind (run row17503Orientation.signs 3 0x91a451a487a1)) = box17503_14_gram1522_run0 := by decide +kernel

theorem box17503_14_gram1522_run : box17503_14_gram1482_right.bind (run row17503Orientation.signs 3 0x91a451a487a1) = box17503_14_gram1522_run0 :=
  box17503_14_gram1522_run0_eq

def box17503_14_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1522_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
def box17503_14_gram1522_left : Option (Grid 11) := box17503_14_gram1522_leftRows.map Grid.ofRows
theorem box17503_14_gram1522_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1522_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1522_left := by decide +kernel

def box17503_14_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1522_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
def box17503_14_gram1522_right : Option (Grid 11) := box17503_14_gram1522_rightRows.map Grid.ofRows
theorem box17503_14_gram1522_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1522_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1522_right := by decide +kernel

theorem box17503_14_gram1565_run : box17503_14_gram1449_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1449_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1449_right

def box17503_14_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1449_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1565_left : Option (Grid 11) := box17503_14_gram1565_leftRows.map Grid.ofRows
theorem box17503_14_gram1565_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1449_right 0 0 1 8 (176708850399454) false = box17503_14_gram1565_left := by decide +kernel

def box17503_14_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1449_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1565_right : Option (Grid 11) := box17503_14_gram1565_rightRows.map Grid.ofRows
theorem box17503_14_gram1565_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1449_right 0 0 1 8 (176708850399454) true = box17503_14_gram1565_right := by decide +kernel

def box17503_14_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1565_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram1587_run0 : Option (Grid 11) := box17503_14_gram1587_run0Rows.map Grid.ofRows
theorem box17503_14_gram1587_run0_eq : (box17503_14_gram1565_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram1587_run0 := by decide +kernel

theorem box17503_14_gram1587_run : box17503_14_gram1565_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram1587_run0 :=
  box17503_14_gram1587_run0_eq

def box17503_14_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1587_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
def box17503_14_gram1587_left : Option (Grid 11) := box17503_14_gram1587_leftRows.map Grid.ofRows
theorem box17503_14_gram1587_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1587_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1587_left := by decide +kernel

def box17503_14_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1587_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
def box17503_14_gram1587_right : Option (Grid 11) := box17503_14_gram1587_rightRows.map Grid.ofRows
theorem box17503_14_gram1587_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1587_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1587_right := by decide +kernel

def box17503_14_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1587_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_14_gram1611_run0 : Option (Grid 11) := box17503_14_gram1611_run0Rows.map Grid.ofRows
theorem box17503_14_gram1611_run0_eq : (box17503_14_gram1587_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram1611_run0 := by decide +kernel

theorem box17503_14_gram1611_run : box17503_14_gram1587_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram1611_run0 :=
  box17503_14_gram1611_run0_eq

def box17503_14_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1611_run0 0 0 8 10 (-65054350993799) false).map Grid.toRows)
def box17503_14_gram1611_left : Option (Grid 11) := box17503_14_gram1611_leftRows.map Grid.ofRows
theorem box17503_14_gram1611_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1611_run0 0 0 8 10 (-65054350993799) false = box17503_14_gram1611_left := by decide +kernel

def box17503_14_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1611_run0 0 0 8 10 (-65054350993799) true).map Grid.toRows)
def box17503_14_gram1611_right : Option (Grid 11) := box17503_14_gram1611_rightRows.map Grid.ofRows
theorem box17503_14_gram1611_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1611_run0 0 0 8 10 (-65054350993799) true = box17503_14_gram1611_right := by decide +kernel

def box17503_14_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1448_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_14_gram1650_run0 : Option (Grid 11) := box17503_14_gram1650_run0Rows.map Grid.ofRows
theorem box17503_14_gram1650_run0_eq : (box17503_14_gram1448_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_14_gram1650_run0 := by decide +kernel

theorem box17503_14_gram1650_run : box17503_14_gram1448_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_14_gram1650_run0 :=
  box17503_14_gram1650_run0_eq

def box17503_14_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram1650_left : Option (Grid 11) := box17503_14_gram1650_leftRows.map Grid.ofRows
theorem box17503_14_gram1650_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram1650_left := by decide +kernel

def box17503_14_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram1650_right : Option (Grid 11) := box17503_14_gram1650_rightRows.map Grid.ofRows
theorem box17503_14_gram1650_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram1650_right := by decide +kernel

theorem box17503_14_gram1651_run : box17503_14_gram1650_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1650_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1650_left

def box17503_14_gram1651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1651_left : Option (Grid 11) := box17503_14_gram1651_leftRows.map Grid.ofRows
theorem box17503_14_gram1651_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_left 0 0 1 8 (176708850399454) false = box17503_14_gram1651_left := by decide +kernel

def box17503_14_gram1651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1651_right : Option (Grid 11) := box17503_14_gram1651_rightRows.map Grid.ofRows
theorem box17503_14_gram1651_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_left 0 0 1 8 (176708850399454) true = box17503_14_gram1651_right := by decide +kernel

theorem box17503_14_gram1652_run : box17503_14_gram1651_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1651_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1651_left

def box17503_14_gram1652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1651_left 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram1652_left : Option (Grid 11) := box17503_14_gram1652_leftRows.map Grid.ofRows
theorem box17503_14_gram1652_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1651_left 0 0 1 10 (139024183135517) false = box17503_14_gram1652_left := by decide +kernel

def box17503_14_gram1652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1651_left 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram1652_right : Option (Grid 11) := box17503_14_gram1652_rightRows.map Grid.ofRows
theorem box17503_14_gram1652_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1651_left 0 0 1 10 (139024183135517) true = box17503_14_gram1652_right := by decide +kernel

def box17503_14_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1652_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
def box17503_14_gram1653_run0 : Option (Grid 11) := box17503_14_gram1653_run0Rows.map Grid.ofRows
theorem box17503_14_gram1653_run0_eq : (box17503_14_gram1652_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_14_gram1653_run0 := by decide +kernel

theorem box17503_14_gram1653_run : box17503_14_gram1652_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_14_gram1653_run0 :=
  box17503_14_gram1653_run0_eq

def box17503_14_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1653_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
def box17503_14_gram1653_left : Option (Grid 11) := box17503_14_gram1653_leftRows.map Grid.ofRows
theorem box17503_14_gram1653_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1653_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1653_left := by decide +kernel

def box17503_14_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1653_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
def box17503_14_gram1653_right : Option (Grid 11) := box17503_14_gram1653_rightRows.map Grid.ofRows
theorem box17503_14_gram1653_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1653_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1653_right := by decide +kernel

def box17503_14_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1652_right.bind (run row17503Orientation.signs 3 0x91a451a4a031))).map Grid.toRows)
def box17503_14_gram1680_run0 : Option (Grid 11) := box17503_14_gram1680_run0Rows.map Grid.ofRows
theorem box17503_14_gram1680_run0_eq : (box17503_14_gram1652_right.bind (run row17503Orientation.signs 3 0x91a451a4a031)) = box17503_14_gram1680_run0 := by decide +kernel

theorem box17503_14_gram1680_run : box17503_14_gram1652_right.bind (run row17503Orientation.signs 3 0x91a451a4a031) = box17503_14_gram1680_run0 :=
  box17503_14_gram1680_run0_eq

def box17503_14_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1680_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
def box17503_14_gram1680_left : Option (Grid 11) := box17503_14_gram1680_leftRows.map Grid.ofRows
theorem box17503_14_gram1680_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1680_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram1680_left := by decide +kernel

def box17503_14_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1680_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
def box17503_14_gram1680_right : Option (Grid 11) := box17503_14_gram1680_rightRows.map Grid.ofRows
theorem box17503_14_gram1680_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1680_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram1680_right := by decide +kernel

def box17503_14_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1651_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031))).map Grid.toRows)
def box17503_14_gram1705_run0 : Option (Grid 11) := box17503_14_gram1705_run0Rows.map Grid.ofRows
theorem box17503_14_gram1705_run0_eq : (box17503_14_gram1651_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031)) = box17503_14_gram1705_run0 := by decide +kernel

theorem box17503_14_gram1705_run : box17503_14_gram1651_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031) = box17503_14_gram1705_run0 :=
  box17503_14_gram1705_run0_eq

def box17503_14_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1705_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram1705_left : Option (Grid 11) := box17503_14_gram1705_leftRows.map Grid.ofRows
theorem box17503_14_gram1705_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1705_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1705_left := by decide +kernel

def box17503_14_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1705_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram1705_right : Option (Grid 11) := box17503_14_gram1705_rightRows.map Grid.ofRows
theorem box17503_14_gram1705_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1705_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1705_right := by decide +kernel

theorem box17503_14_gram1732_run : box17503_14_gram1650_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1650_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1650_right

def box17503_14_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1732_left : Option (Grid 11) := box17503_14_gram1732_leftRows.map Grid.ofRows
theorem box17503_14_gram1732_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_right 0 0 1 8 (176708850399454) false = box17503_14_gram1732_left := by decide +kernel

def box17503_14_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1650_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1732_right : Option (Grid 11) := box17503_14_gram1732_rightRows.map Grid.ofRows
theorem box17503_14_gram1732_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1650_right 0 0 1 8 (176708850399454) true = box17503_14_gram1732_right := by decide +kernel

theorem box17503_14_gram1733_run : box17503_14_gram1732_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1732_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1732_left

def box17503_14_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1732_left 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram1733_left : Option (Grid 11) := box17503_14_gram1733_leftRows.map Grid.ofRows
theorem box17503_14_gram1733_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1732_left 0 0 1 10 (139024183135517) false = box17503_14_gram1733_left := by decide +kernel

def box17503_14_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1732_left 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram1733_right : Option (Grid 11) := box17503_14_gram1733_rightRows.map Grid.ofRows
theorem box17503_14_gram1733_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1732_left 0 0 1 10 (139024183135517) true = box17503_14_gram1733_right := by decide +kernel

def box17503_14_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1732_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_14_gram1764_run0 : Option (Grid 11) := box17503_14_gram1764_run0Rows.map Grid.ofRows
theorem box17503_14_gram1764_run0_eq : (box17503_14_gram1732_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_14_gram1764_run0 := by decide +kernel

theorem box17503_14_gram1764_run : box17503_14_gram1732_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_14_gram1764_run0 :=
  box17503_14_gram1764_run0_eq

def box17503_14_gram1764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1764_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram1764_left : Option (Grid 11) := box17503_14_gram1764_leftRows.map Grid.ofRows
theorem box17503_14_gram1764_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1764_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1764_left := by decide +kernel

def box17503_14_gram1764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1764_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram1764_right : Option (Grid 11) := box17503_14_gram1764_rightRows.map Grid.ofRows
theorem box17503_14_gram1764_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1764_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1764_right := by decide +kernel

theorem box17503_14_gram1765_run : box17503_14_gram1764_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1764_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1764_left

def box17503_14_gram1765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1764_left 0 0 8 10 (-65054350993799) false).map Grid.toRows)
def box17503_14_gram1765_left : Option (Grid 11) := box17503_14_gram1765_leftRows.map Grid.ofRows
theorem box17503_14_gram1765_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1764_left 0 0 8 10 (-65054350993799) false = box17503_14_gram1765_left := by decide +kernel

def box17503_14_gram1765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1764_left 0 0 8 10 (-65054350993799) true).map Grid.toRows)
def box17503_14_gram1765_right : Option (Grid 11) := box17503_14_gram1765_rightRows.map Grid.ofRows
theorem box17503_14_gram1765_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1764_left 0 0 8 10 (-65054350993799) true = box17503_14_gram1765_right := by decide +kernel

theorem box17503_14_gram1821_run : box17503_14_gram1363_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1363_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1363_right

def box17503_14_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1363_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram1821_left : Option (Grid 11) := box17503_14_gram1821_leftRows.map Grid.ofRows
theorem box17503_14_gram1821_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1363_right 0 0 1 8 (152751990878627) false = box17503_14_gram1821_left := by decide +kernel

def box17503_14_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1363_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram1821_right : Option (Grid 11) := box17503_14_gram1821_rightRows.map Grid.ofRows
theorem box17503_14_gram1821_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1363_right 0 0 1 8 (152751990878627) true = box17503_14_gram1821_right := by decide +kernel

def box17503_14_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1821_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_14_gram1822_run0 : Option (Grid 11) := box17503_14_gram1822_run0Rows.map Grid.ofRows
theorem box17503_14_gram1822_run0_eq : (box17503_14_gram1821_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram1822_run0 := by decide +kernel

theorem box17503_14_gram1822_run : box17503_14_gram1821_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram1822_run0 :=
  box17503_14_gram1822_run0_eq

def box17503_14_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1822_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram1822_left : Option (Grid 11) := box17503_14_gram1822_leftRows.map Grid.ofRows
theorem box17503_14_gram1822_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1822_run0 0 0 1 10 (126695877778564) false = box17503_14_gram1822_left := by decide +kernel

def box17503_14_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1822_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram1822_right : Option (Grid 11) := box17503_14_gram1822_rightRows.map Grid.ofRows
theorem box17503_14_gram1822_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1822_run0 0 0 1 10 (126695877778564) true = box17503_14_gram1822_right := by decide +kernel

def box17503_14_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1822_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
def box17503_14_gram1842_run0 : Option (Grid 11) := box17503_14_gram1842_run0Rows.map Grid.ofRows
theorem box17503_14_gram1842_run0_eq : (box17503_14_gram1822_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_14_gram1842_run0 := by decide +kernel

theorem box17503_14_gram1842_run : box17503_14_gram1822_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_14_gram1842_run0 :=
  box17503_14_gram1842_run0_eq

def box17503_14_gram1842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1842_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram1842_left : Option (Grid 11) := box17503_14_gram1842_leftRows.map Grid.ofRows
theorem box17503_14_gram1842_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1842_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram1842_left := by decide +kernel

def box17503_14_gram1842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1842_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram1842_right : Option (Grid 11) := box17503_14_gram1842_rightRows.map Grid.ofRows
theorem box17503_14_gram1842_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1842_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram1842_right := by decide +kernel

def box17503_14_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1821_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram1877_run0 : Option (Grid 11) := box17503_14_gram1877_run0Rows.map Grid.ofRows
theorem box17503_14_gram1877_run0_eq : (box17503_14_gram1821_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram1877_run0 := by decide +kernel

theorem box17503_14_gram1877_run : box17503_14_gram1821_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram1877_run0 :=
  box17503_14_gram1877_run0_eq

def box17503_14_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1877_run0 0 0 1 10 (126695877778564) false).map Grid.toRows)
def box17503_14_gram1877_left : Option (Grid 11) := box17503_14_gram1877_leftRows.map Grid.ofRows
theorem box17503_14_gram1877_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1877_run0 0 0 1 10 (126695877778564) false = box17503_14_gram1877_left := by decide +kernel

def box17503_14_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1877_run0 0 0 1 10 (126695877778564) true).map Grid.toRows)
def box17503_14_gram1877_right : Option (Grid 11) := box17503_14_gram1877_rightRows.map Grid.ofRows
theorem box17503_14_gram1877_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1877_run0 0 0 1 10 (126695877778564) true = box17503_14_gram1877_right := by decide +kernel

theorem box17503_14_gram1878_run : box17503_14_gram1877_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1877_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1877_left

def box17503_14_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1877_left 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram1878_left : Option (Grid 11) := box17503_14_gram1878_leftRows.map Grid.ofRows
theorem box17503_14_gram1878_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1877_left 0 0 8 10 (-28069434922940) false = box17503_14_gram1878_left := by decide +kernel

def box17503_14_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1877_left 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram1878_right : Option (Grid 11) := box17503_14_gram1878_rightRows.map Grid.ofRows
theorem box17503_14_gram1878_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1877_left 0 0 8 10 (-28069434922940) true = box17503_14_gram1878_right := by decide +kernel

theorem box17503_14_gram1879_run : box17503_14_gram1878_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1878_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1878_left

def box17503_14_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1878_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1879_left : Option (Grid 11) := box17503_14_gram1879_leftRows.map Grid.ofRows
theorem box17503_14_gram1879_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1878_left 0 0 1 8 (176708850399454) false = box17503_14_gram1879_left := by decide +kernel

def box17503_14_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1878_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1879_right : Option (Grid 11) := box17503_14_gram1879_rightRows.map Grid.ofRows
theorem box17503_14_gram1879_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1878_left 0 0 1 8 (176708850399454) true = box17503_14_gram1879_right := by decide +kernel

def box17503_14_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1879_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram1899_run0 : Option (Grid 11) := box17503_14_gram1899_run0Rows.map Grid.ofRows
theorem box17503_14_gram1899_run0_eq : (box17503_14_gram1879_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram1899_run0 := by decide +kernel

theorem box17503_14_gram1899_run : box17503_14_gram1879_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram1899_run0 :=
  box17503_14_gram1899_run0_eq

def box17503_14_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1899_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
def box17503_14_gram1899_left : Option (Grid 11) := box17503_14_gram1899_leftRows.map Grid.ofRows
theorem box17503_14_gram1899_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1899_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1899_left := by decide +kernel

def box17503_14_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1899_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
def box17503_14_gram1899_right : Option (Grid 11) := box17503_14_gram1899_rightRows.map Grid.ofRows
theorem box17503_14_gram1899_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1899_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1899_right := by decide +kernel

def box17503_14_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1878_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_14_gram1954_run0 : Option (Grid 11) := box17503_14_gram1954_run0Rows.map Grid.ofRows
theorem box17503_14_gram1954_run0_eq : (box17503_14_gram1878_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_14_gram1954_run0 := by decide +kernel

theorem box17503_14_gram1954_run : box17503_14_gram1878_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_14_gram1954_run0 :=
  box17503_14_gram1954_run0_eq

def box17503_14_gram1954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1954_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram1954_left : Option (Grid 11) := box17503_14_gram1954_leftRows.map Grid.ofRows
theorem box17503_14_gram1954_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1954_run0 0 0 1 8 (176708850399454) false = box17503_14_gram1954_left := by decide +kernel

def box17503_14_gram1954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1954_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram1954_right : Option (Grid 11) := box17503_14_gram1954_rightRows.map Grid.ofRows
theorem box17503_14_gram1954_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1954_run0 0 0 1 8 (176708850399454) true = box17503_14_gram1954_right := by decide +kernel

def box17503_14_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1954_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
def box17503_14_gram1968_run0 : Option (Grid 11) := box17503_14_gram1968_run0Rows.map Grid.ofRows
theorem box17503_14_gram1968_run0_eq : (box17503_14_gram1954_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_14_gram1968_run0 := by decide +kernel

theorem box17503_14_gram1968_run : box17503_14_gram1954_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_14_gram1968_run0 :=
  box17503_14_gram1968_run0_eq

def box17503_14_gram1968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1968_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
def box17503_14_gram1968_left : Option (Grid 11) := box17503_14_gram1968_leftRows.map Grid.ofRows
theorem box17503_14_gram1968_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1968_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1968_left := by decide +kernel

def box17503_14_gram1968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1968_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
def box17503_14_gram1968_right : Option (Grid 11) := box17503_14_gram1968_rightRows.map Grid.ofRows
theorem box17503_14_gram1968_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1968_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1968_right := by decide +kernel

def box17503_14_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1877_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_14_gram2001_run0 : Option (Grid 11) := box17503_14_gram2001_run0Rows.map Grid.ofRows
theorem box17503_14_gram2001_run0_eq : (box17503_14_gram1877_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_14_gram2001_run0 := by decide +kernel

theorem box17503_14_gram2001_run : box17503_14_gram1877_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_14_gram2001_run0 :=
  box17503_14_gram2001_run0_eq

def box17503_14_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram2001_left : Option (Grid 11) := box17503_14_gram2001_leftRows.map Grid.ofRows
theorem box17503_14_gram2001_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram2001_left := by decide +kernel

def box17503_14_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram2001_right : Option (Grid 11) := box17503_14_gram2001_rightRows.map Grid.ofRows
theorem box17503_14_gram2001_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram2001_right := by decide +kernel

theorem box17503_14_gram2002_run : box17503_14_gram2001_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2001_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2001_left

def box17503_14_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram2002_left : Option (Grid 11) := box17503_14_gram2002_leftRows.map Grid.ofRows
theorem box17503_14_gram2002_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_left 0 0 1 8 (176708850399454) false = box17503_14_gram2002_left := by decide +kernel

def box17503_14_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram2002_right : Option (Grid 11) := box17503_14_gram2002_rightRows.map Grid.ofRows
theorem box17503_14_gram2002_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_left 0 0 1 8 (176708850399454) true = box17503_14_gram2002_right := by decide +kernel

def box17503_14_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2002_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_14_gram2003_run0 : Option (Grid 11) := box17503_14_gram2003_run0Rows.map Grid.ofRows
theorem box17503_14_gram2003_run0_eq : (box17503_14_gram2002_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_14_gram2003_run0 := by decide +kernel

theorem box17503_14_gram2003_run : box17503_14_gram2002_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_14_gram2003_run0 :=
  box17503_14_gram2003_run0_eq

def box17503_14_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2003_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram2003_left : Option (Grid 11) := box17503_14_gram2003_leftRows.map Grid.ofRows
theorem box17503_14_gram2003_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2003_run0 0 0 1 10 (139024183135517) false = box17503_14_gram2003_left := by decide +kernel

def box17503_14_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2003_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram2003_right : Option (Grid 11) := box17503_14_gram2003_rightRows.map Grid.ofRows
theorem box17503_14_gram2003_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2003_run0 0 0 1 10 (139024183135517) true = box17503_14_gram2003_right := by decide +kernel

def box17503_14_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2002_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram2038_run0 : Option (Grid 11) := box17503_14_gram2038_run0Rows.map Grid.ofRows
theorem box17503_14_gram2038_run0_eq : (box17503_14_gram2002_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram2038_run0 := by decide +kernel

theorem box17503_14_gram2038_run : box17503_14_gram2002_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram2038_run0 :=
  box17503_14_gram2038_run0_eq

def box17503_14_gram2038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2038_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram2038_left : Option (Grid 11) := box17503_14_gram2038_leftRows.map Grid.ofRows
theorem box17503_14_gram2038_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2038_run0 0 0 1 10 (139024183135517) false = box17503_14_gram2038_left := by decide +kernel

def box17503_14_gram2038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2038_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram2038_right : Option (Grid 11) := box17503_14_gram2038_rightRows.map Grid.ofRows
theorem box17503_14_gram2038_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2038_run0 0 0 1 10 (139024183135517) true = box17503_14_gram2038_right := by decide +kernel

theorem box17503_14_gram2093_run : box17503_14_gram2001_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2001_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2001_right

def box17503_14_gram2093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram2093_left : Option (Grid 11) := box17503_14_gram2093_leftRows.map Grid.ofRows
theorem box17503_14_gram2093_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_right 0 0 1 8 (176708850399454) false = box17503_14_gram2093_left := by decide +kernel

def box17503_14_gram2093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2001_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram2093_right : Option (Grid 11) := box17503_14_gram2093_rightRows.map Grid.ofRows
theorem box17503_14_gram2093_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2001_right 0 0 1 8 (176708850399454) true = box17503_14_gram2093_right := by decide +kernel

def box17503_14_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2093_left.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
def box17503_14_gram2094_run0 : Option (Grid 11) := box17503_14_gram2094_run0Rows.map Grid.ofRows
theorem box17503_14_gram2094_run0_eq : (box17503_14_gram2093_left.bind (run row17503Orientation.signs 1 0x9041)) = box17503_14_gram2094_run0 := by decide +kernel

theorem box17503_14_gram2094_run : box17503_14_gram2093_left.bind (run row17503Orientation.signs 1 0x9041) = box17503_14_gram2094_run0 :=
  box17503_14_gram2094_run0_eq

def box17503_14_gram2094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2094_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram2094_left : Option (Grid 11) := box17503_14_gram2094_leftRows.map Grid.ofRows
theorem box17503_14_gram2094_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2094_run0 0 0 1 10 (139024183135517) false = box17503_14_gram2094_left := by decide +kernel

def box17503_14_gram2094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2094_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram2094_right : Option (Grid 11) := box17503_14_gram2094_rightRows.map Grid.ofRows
theorem box17503_14_gram2094_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2094_run0 0 0 1 10 (139024183135517) true = box17503_14_gram2094_right := by decide +kernel

def box17503_14_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2093_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_14_gram2131_run0 : Option (Grid 11) := box17503_14_gram2131_run0Rows.map Grid.ofRows
theorem box17503_14_gram2131_run0_eq : (box17503_14_gram2093_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_14_gram2131_run0 := by decide +kernel

theorem box17503_14_gram2131_run : box17503_14_gram2093_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_14_gram2131_run0 :=
  box17503_14_gram2131_run0_eq

def box17503_14_gram2131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2131_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
def box17503_14_gram2131_left : Option (Grid 11) := box17503_14_gram2131_leftRows.map Grid.ofRows
theorem box17503_14_gram2131_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2131_run0 0 0 1 10 (139024183135517) false = box17503_14_gram2131_left := by decide +kernel

def box17503_14_gram2131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2131_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
def box17503_14_gram2131_right : Option (Grid 11) := box17503_14_gram2131_rightRows.map Grid.ofRows
theorem box17503_14_gram2131_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2131_run0 0 0 1 10 (139024183135517) true = box17503_14_gram2131_right := by decide +kernel

def box17503_14_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1362_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_14_gram2172_run0 : Option (Grid 11) := box17503_14_gram2172_run0Rows.map Grid.ofRows
theorem box17503_14_gram2172_run0_eq : (box17503_14_gram1362_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram2172_run0 := by decide +kernel

theorem box17503_14_gram2172_run : box17503_14_gram1362_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram2172_run0 :=
  box17503_14_gram2172_run0_eq

def box17503_14_gram2172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_run0 0 0 8 10 (-52726045636846) false).map Grid.toRows)
def box17503_14_gram2172_left : Option (Grid 11) := box17503_14_gram2172_leftRows.map Grid.ofRows
theorem box17503_14_gram2172_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_run0 0 0 8 10 (-52726045636846) false = box17503_14_gram2172_left := by decide +kernel

def box17503_14_gram2172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_run0 0 0 8 10 (-52726045636846) true).map Grid.toRows)
def box17503_14_gram2172_right : Option (Grid 11) := box17503_14_gram2172_rightRows.map Grid.ofRows
theorem box17503_14_gram2172_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_run0 0 0 8 10 (-52726045636846) true = box17503_14_gram2172_right := by decide +kernel

theorem box17503_14_gram2173_run : box17503_14_gram2172_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2172_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2172_left

def box17503_14_gram2173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_left 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram2173_left : Option (Grid 11) := box17503_14_gram2173_leftRows.map Grid.ofRows
theorem box17503_14_gram2173_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_left 0 0 1 8 (152751990878627) false = box17503_14_gram2173_left := by decide +kernel

def box17503_14_gram2173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_left 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram2173_right : Option (Grid 11) := box17503_14_gram2173_rightRows.map Grid.ofRows
theorem box17503_14_gram2173_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_left 0 0 1 8 (152751990878627) true = box17503_14_gram2173_right := by decide +kernel

theorem box17503_14_gram2174_run : box17503_14_gram2173_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2173_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2173_left

def box17503_14_gram2174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2173_left 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram2174_left : Option (Grid 11) := box17503_14_gram2174_leftRows.map Grid.ofRows
theorem box17503_14_gram2174_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2173_left 0 0 1 10 (176009099206376) false = box17503_14_gram2174_left := by decide +kernel

def box17503_14_gram2174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2173_left 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram2174_right : Option (Grid 11) := box17503_14_gram2174_rightRows.map Grid.ofRows
theorem box17503_14_gram2174_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2173_left 0 0 1 10 (176009099206376) true = box17503_14_gram2174_right := by decide +kernel

theorem box17503_14_gram2175_run : box17503_14_gram2174_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2174_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2174_left

def box17503_14_gram2175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2174_left 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram2175_left : Option (Grid 11) := box17503_14_gram2175_leftRows.map Grid.ofRows
theorem box17503_14_gram2175_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2174_left 0 0 8 10 (-77382656350752) false = box17503_14_gram2175_left := by decide +kernel

def box17503_14_gram2175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2174_left 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram2175_right : Option (Grid 11) := box17503_14_gram2175_rightRows.map Grid.ofRows
theorem box17503_14_gram2175_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2174_left 0 0 8 10 (-77382656350752) true = box17503_14_gram2175_right := by decide +kernel

def box17503_14_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2174_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_14_gram2240_run0 : Option (Grid 11) := box17503_14_gram2240_run0Rows.map Grid.ofRows
theorem box17503_14_gram2240_run0_eq : (box17503_14_gram2174_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram2240_run0 := by decide +kernel

theorem box17503_14_gram2240_run : box17503_14_gram2174_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram2240_run0 :=
  box17503_14_gram2240_run0_eq

def box17503_14_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2240_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram2240_left : Option (Grid 11) := box17503_14_gram2240_leftRows.map Grid.ofRows
theorem box17503_14_gram2240_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2240_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram2240_left := by decide +kernel

def box17503_14_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2240_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram2240_right : Option (Grid 11) := box17503_14_gram2240_rightRows.map Grid.ofRows
theorem box17503_14_gram2240_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2240_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram2240_right := by decide +kernel

theorem box17503_14_gram2275_run : box17503_14_gram2173_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2173_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2173_right

def box17503_14_gram2275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2173_right 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram2275_left : Option (Grid 11) := box17503_14_gram2275_leftRows.map Grid.ofRows
theorem box17503_14_gram2275_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2173_right 0 0 1 10 (176009099206376) false = box17503_14_gram2275_left := by decide +kernel

def box17503_14_gram2275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2173_right 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram2275_right : Option (Grid 11) := box17503_14_gram2275_rightRows.map Grid.ofRows
theorem box17503_14_gram2275_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2173_right 0 0 1 10 (176009099206376) true = box17503_14_gram2275_right := by decide +kernel

def box17503_14_gram2276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2275_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
def box17503_14_gram2276_run0 : Option (Grid 11) := box17503_14_gram2276_run0Rows.map Grid.ofRows
theorem box17503_14_gram2276_run0_eq : (box17503_14_gram2275_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_14_gram2276_run0 := by decide +kernel

theorem box17503_14_gram2276_run : box17503_14_gram2275_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_14_gram2276_run0 :=
  box17503_14_gram2276_run0_eq

def box17503_14_gram2276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2276_run0 0 0 8 10 (-77382656350752) false).map Grid.toRows)
def box17503_14_gram2276_left : Option (Grid 11) := box17503_14_gram2276_leftRows.map Grid.ofRows
theorem box17503_14_gram2276_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2276_run0 0 0 8 10 (-77382656350752) false = box17503_14_gram2276_left := by decide +kernel

def box17503_14_gram2276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2276_run0 0 0 8 10 (-77382656350752) true).map Grid.toRows)
def box17503_14_gram2276_right : Option (Grid 11) := box17503_14_gram2276_rightRows.map Grid.ofRows
theorem box17503_14_gram2276_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2276_run0 0 0 8 10 (-77382656350752) true = box17503_14_gram2276_right := by decide +kernel

theorem box17503_14_gram2290_run : box17503_14_gram2276_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2276_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2276_right

def box17503_14_gram2290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2276_right 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram2290_left : Option (Grid 11) := box17503_14_gram2290_leftRows.map Grid.ofRows
theorem box17503_14_gram2290_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2276_right 0 0 1 8 (176708850399454) false = box17503_14_gram2290_left := by decide +kernel

def box17503_14_gram2290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2276_right 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram2290_right : Option (Grid 11) := box17503_14_gram2290_rightRows.map Grid.ofRows
theorem box17503_14_gram2290_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2276_right 0 0 1 8 (176708850399454) true = box17503_14_gram2290_right := by decide +kernel

def box17503_14_gram2291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2290_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_14_gram2291_run0 : Option (Grid 11) := box17503_14_gram2291_run0Rows.map Grid.ofRows
theorem box17503_14_gram2291_run0_eq : (box17503_14_gram2290_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram2291_run0 := by decide +kernel

theorem box17503_14_gram2291_run : box17503_14_gram2290_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram2291_run0 :=
  box17503_14_gram2291_run0_eq

def box17503_14_gram2291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2291_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
def box17503_14_gram2291_left : Option (Grid 11) := box17503_14_gram2291_leftRows.map Grid.ofRows
theorem box17503_14_gram2291_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2291_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2291_left := by decide +kernel

def box17503_14_gram2291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2291_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
def box17503_14_gram2291_right : Option (Grid 11) := box17503_14_gram2291_rightRows.map Grid.ofRows
theorem box17503_14_gram2291_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2291_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2291_right := by decide +kernel

theorem box17503_14_gram2334_run : box17503_14_gram2172_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2172_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2172_right

def box17503_14_gram2334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_right 0 0 1 8 (152751990878627) false).map Grid.toRows)
def box17503_14_gram2334_left : Option (Grid 11) := box17503_14_gram2334_leftRows.map Grid.ofRows
theorem box17503_14_gram2334_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_right 0 0 1 8 (152751990878627) false = box17503_14_gram2334_left := by decide +kernel

def box17503_14_gram2334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2172_right 0 0 1 8 (152751990878627) true).map Grid.toRows)
def box17503_14_gram2334_right : Option (Grid 11) := box17503_14_gram2334_rightRows.map Grid.ofRows
theorem box17503_14_gram2334_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2172_right 0 0 1 8 (152751990878627) true = box17503_14_gram2334_right := by decide +kernel

def box17503_14_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2334_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_14_gram2335_run0 : Option (Grid 11) := box17503_14_gram2335_run0Rows.map Grid.ofRows
theorem box17503_14_gram2335_run0_eq : (box17503_14_gram2334_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram2335_run0 := by decide +kernel

theorem box17503_14_gram2335_run : box17503_14_gram2334_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram2335_run0 :=
  box17503_14_gram2335_run0_eq

def box17503_14_gram2335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2335_run0 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram2335_left : Option (Grid 11) := box17503_14_gram2335_leftRows.map Grid.ofRows
theorem box17503_14_gram2335_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2335_run0 0 0 1 10 (176009099206376) false = box17503_14_gram2335_left := by decide +kernel

def box17503_14_gram2335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2335_run0 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram2335_right : Option (Grid 11) := box17503_14_gram2335_rightRows.map Grid.ofRows
theorem box17503_14_gram2335_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2335_run0 0 0 1 10 (176009099206376) true = box17503_14_gram2335_right := by decide +kernel

def box17503_14_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2335_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_14_gram2336_run0 : Option (Grid 11) := box17503_14_gram2336_run0Rows.map Grid.ofRows
theorem box17503_14_gram2336_run0_eq : (box17503_14_gram2335_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram2336_run0 := by decide +kernel

theorem box17503_14_gram2336_run : box17503_14_gram2335_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram2336_run0 :=
  box17503_14_gram2336_run0_eq

def box17503_14_gram2336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2336_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram2336_left : Option (Grid 11) := box17503_14_gram2336_leftRows.map Grid.ofRows
theorem box17503_14_gram2336_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2336_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram2336_left := by decide +kernel

def box17503_14_gram2336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2336_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram2336_right : Option (Grid 11) := box17503_14_gram2336_rightRows.map Grid.ofRows
theorem box17503_14_gram2336_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2336_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram2336_right := by decide +kernel

def box17503_14_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2335_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_14_gram2387_run0 : Option (Grid 11) := box17503_14_gram2387_run0Rows.map Grid.ofRows
theorem box17503_14_gram2387_run0_eq : (box17503_14_gram2335_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram2387_run0 := by decide +kernel

theorem box17503_14_gram2387_run : box17503_14_gram2335_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram2387_run0 :=
  box17503_14_gram2387_run0_eq

def box17503_14_gram2387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2387_run0 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram2387_left : Option (Grid 11) := box17503_14_gram2387_leftRows.map Grid.ofRows
theorem box17503_14_gram2387_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2387_run0 0 0 8 10 (-28069434922940) false = box17503_14_gram2387_left := by decide +kernel

def box17503_14_gram2387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2387_run0 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram2387_right : Option (Grid 11) := box17503_14_gram2387_rightRows.map Grid.ofRows
theorem box17503_14_gram2387_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2387_run0 0 0 8 10 (-28069434922940) true = box17503_14_gram2387_right := by decide +kernel

theorem box17503_14_gram2438_run : box17503_14_gram2334_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2334_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2334_right

def box17503_14_gram2438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2334_right 0 0 1 10 (176009099206376) false).map Grid.toRows)
def box17503_14_gram2438_left : Option (Grid 11) := box17503_14_gram2438_leftRows.map Grid.ofRows
theorem box17503_14_gram2438_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2334_right 0 0 1 10 (176009099206376) false = box17503_14_gram2438_left := by decide +kernel

def box17503_14_gram2438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2334_right 0 0 1 10 (176009099206376) true).map Grid.toRows)
def box17503_14_gram2438_right : Option (Grid 11) := box17503_14_gram2438_rightRows.map Grid.ofRows
theorem box17503_14_gram2438_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2334_right 0 0 1 10 (176009099206376) true = box17503_14_gram2438_right := by decide +kernel

theorem box17503_14_gram2439_run : box17503_14_gram2438_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2438_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2438_left

def box17503_14_gram2439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2438_left 0 0 8 10 (-28069434922940) false).map Grid.toRows)
def box17503_14_gram2439_left : Option (Grid 11) := box17503_14_gram2439_leftRows.map Grid.ofRows
theorem box17503_14_gram2439_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2438_left 0 0 8 10 (-28069434922940) false = box17503_14_gram2439_left := by decide +kernel

def box17503_14_gram2439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2438_left 0 0 8 10 (-28069434922940) true).map Grid.toRows)
def box17503_14_gram2439_right : Option (Grid 11) := box17503_14_gram2439_rightRows.map Grid.ofRows
theorem box17503_14_gram2439_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2438_left 0 0 8 10 (-28069434922940) true = box17503_14_gram2439_right := by decide +kernel

theorem box17503_14_gram2440_run : box17503_14_gram2439_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2439_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2439_left

def box17503_14_gram2440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2439_left 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram2440_left : Option (Grid 11) := box17503_14_gram2440_leftRows.map Grid.ofRows
theorem box17503_14_gram2440_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2439_left 0 0 1 8 (176708850399454) false = box17503_14_gram2440_left := by decide +kernel

def box17503_14_gram2440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2439_left 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram2440_right : Option (Grid 11) := box17503_14_gram2440_rightRows.map Grid.ofRows
theorem box17503_14_gram2440_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2439_left 0 0 1 8 (176708850399454) true = box17503_14_gram2440_right := by decide +kernel

def box17503_14_gram2481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2439_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
def box17503_14_gram2481_run0 : Option (Grid 11) := box17503_14_gram2481_run0Rows.map Grid.ofRows
theorem box17503_14_gram2481_run0_eq : (box17503_14_gram2439_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_14_gram2481_run0 := by decide +kernel

theorem box17503_14_gram2481_run : box17503_14_gram2439_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_14_gram2481_run0 :=
  box17503_14_gram2481_run0_eq

def box17503_14_gram2481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2481_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
def box17503_14_gram2481_left : Option (Grid 11) := box17503_14_gram2481_leftRows.map Grid.ofRows
theorem box17503_14_gram2481_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2481_run0 0 0 1 8 (176708850399454) false = box17503_14_gram2481_left := by decide +kernel

def box17503_14_gram2481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2481_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
def box17503_14_gram2481_right : Option (Grid 11) := box17503_14_gram2481_rightRows.map Grid.ofRows
theorem box17503_14_gram2481_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2481_run0 0 0 1 8 (176708850399454) true = box17503_14_gram2481_right := by decide +kernel

theorem box17503_14_gram2482_run : box17503_14_gram2481_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2481_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2481_left

def box17503_14_gram2482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2481_left 0 0 1 10 (163680793849423) false).map Grid.toRows)
def box17503_14_gram2482_left : Option (Grid 11) := box17503_14_gram2482_leftRows.map Grid.ofRows
theorem box17503_14_gram2482_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2481_left 0 0 1 10 (163680793849423) false = box17503_14_gram2482_left := by decide +kernel

def box17503_14_gram2482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2481_left 0 0 1 10 (163680793849423) true).map Grid.toRows)
def box17503_14_gram2482_right : Option (Grid 11) := box17503_14_gram2482_rightRows.map Grid.ofRows
theorem box17503_14_gram2482_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2481_left 0 0 1 10 (163680793849423) true = box17503_14_gram2482_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
