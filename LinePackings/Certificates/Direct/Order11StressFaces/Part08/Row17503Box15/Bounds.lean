module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (200665709920282, 201095574986278)))).map Grid.toRows)
def box17503_15_start : Option (Grid 11) := box17503_15_startRows.map Grid.ofRows
theorem box17503_15_start_eq : (some (angleStart row17503Pattern row17503Cuts (200665709920282, 201095574986278))) = box17503_15_start := by decide +kernel

def box17503_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_15_gram0_run0 : Option (Grid 11) := box17503_15_gram0_run0Rows.map Grid.ofRows
theorem box17503_15_gram0_run0_eq : (box17503_15_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210213032102130321040312130)) = box17503_15_gram0_run0 := by decide +kernel

def box17503_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210))).map Grid.toRows)
def box17503_15_gram0_run8 : Option (Grid 11) := box17503_15_gram0_run8Rows.map Grid.ofRows
theorem box17503_15_gram0_run8_eq : (box17503_15_gram0_run0.bind (run row17503Orientation.signs 7 0x6120213032102130321021303210)) = box17503_15_gram0_run8 := by decide +kernel

theorem box17503_15_gram0_run : box17503_15_start.bind (run row17503Orientation.signs 15 0x612021303210213032102130321021303210213032102130321040312130) = box17503_15_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x612021303210213032102130321021303210213032102130321040312130 box17503_15_gram0_run0_eq (box17503_15_gram0_run8_eq)

def box17503_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram0_run8 0 0 1 10 (102866451440838) false).map Grid.toRows)
def box17503_15_gram0_left : Option (Grid 11) := box17503_15_gram0_leftRows.map Grid.ofRows
theorem box17503_15_gram0_left_eq : splitChild? row17503Orientation.signs box17503_15_gram0_run8 0 0 1 10 (102866451440838) false = box17503_15_gram0_left := by decide +kernel

def box17503_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram0_run8 0 0 1 10 (102866451440838) true).map Grid.toRows)
def box17503_15_gram0_right : Option (Grid 11) := box17503_15_gram0_rightRows.map Grid.ofRows
theorem box17503_15_gram0_right_eq : splitChild? row17503Orientation.signs box17503_15_gram0_run8 0 0 1 10 (102866451440838) true = box17503_15_gram0_right := by decide +kernel

theorem box17503_15_gram1_run : box17503_15_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram0_left

def box17503_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram0_left 0 0 8 10 (-102866451440838) false).map Grid.toRows)
def box17503_15_gram1_left : Option (Grid 11) := box17503_15_gram1_leftRows.map Grid.ofRows
theorem box17503_15_gram1_left_eq : splitChild? row17503Orientation.signs box17503_15_gram0_left 0 0 8 10 (-102866451440838) false = box17503_15_gram1_left := by decide +kernel

def box17503_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram0_left 0 0 8 10 (-102866451440838) true).map Grid.toRows)
def box17503_15_gram1_right : Option (Grid 11) := box17503_15_gram1_rightRows.map Grid.ofRows
theorem box17503_15_gram1_right_eq : splitChild? row17503Orientation.signs box17503_15_gram0_left 0 0 8 10 (-102866451440838) true = box17503_15_gram1_right := by decide +kernel

def box17503_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_15_gram2_run0 : Option (Grid 11) := box17503_15_gram2_run0Rows.map Grid.ofRows
theorem box17503_15_gram2_run0_eq : (box17503_15_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_15_gram2_run0 := by decide +kernel

theorem box17503_15_gram2_run : box17503_15_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_15_gram2_run0 :=
  box17503_15_gram2_run0_eq

def box17503_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2_run0 0 0 1 8 (105619816064869) false).map Grid.toRows)
def box17503_15_gram2_left : Option (Grid 11) := box17503_15_gram2_leftRows.map Grid.ofRows
theorem box17503_15_gram2_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2_run0 0 0 1 8 (105619816064869) false = box17503_15_gram2_left := by decide +kernel

def box17503_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2_run0 0 0 1 8 (105619816064869) true).map Grid.toRows)
def box17503_15_gram2_right : Option (Grid 11) := box17503_15_gram2_rightRows.map Grid.ofRows
theorem box17503_15_gram2_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2_run0 0 0 1 8 (105619816064869) true = box17503_15_gram2_right := by decide +kernel

theorem box17503_15_gram52_run : box17503_15_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2_right

def box17503_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2_right 0 0 1 10 (53751889668118) false).map Grid.toRows)
def box17503_15_gram52_left : Option (Grid 11) := box17503_15_gram52_leftRows.map Grid.ofRows
theorem box17503_15_gram52_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2_right 0 0 1 10 (53751889668118) false = box17503_15_gram52_left := by decide +kernel

def box17503_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2_right 0 0 1 10 (53751889668118) true).map Grid.toRows)
def box17503_15_gram52_right : Option (Grid 11) := box17503_15_gram52_rightRows.map Grid.ofRows
theorem box17503_15_gram52_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2_right 0 0 1 10 (53751889668118) true = box17503_15_gram52_right := by decide +kernel

theorem box17503_15_gram53_run : box17503_15_gram52_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram52_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram52_left

def box17503_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram52_left 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram53_left : Option (Grid 11) := box17503_15_gram53_leftRows.map Grid.ofRows
theorem box17503_15_gram53_left_eq : splitChild? row17503Orientation.signs box17503_15_gram52_left 0 0 8 10 (-151981013213558) false = box17503_15_gram53_left := by decide +kernel

def box17503_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram52_left 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram53_right : Option (Grid 11) := box17503_15_gram53_rightRows.map Grid.ofRows
theorem box17503_15_gram53_right_eq : splitChild? row17503Orientation.signs box17503_15_gram52_left 0 0 8 10 (-151981013213558) true = box17503_15_gram53_right := by decide +kernel

def box17503_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram53_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a5))).map Grid.toRows)
def box17503_15_gram54_run0 : Option (Grid 11) := box17503_15_gram54_run0Rows.map Grid.ofRows
theorem box17503_15_gram54_run0_eq : (box17503_15_gram53_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a5)) = box17503_15_gram54_run0 := by decide +kernel

def box17503_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram54_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5))).map Grid.toRows)
def box17503_15_gram54_run8 : Option (Grid 11) := box17503_15_gram54_run8Rows.map Grid.ofRows
theorem box17503_15_gram54_run8_eq : (box17503_15_gram54_run0.bind (run row17503Orientation.signs 3 0x82a5a28582a5)) = box17503_15_gram54_run8 := by decide +kernel

theorem box17503_15_gram54_run : box17503_15_gram53_left.bind (run row17503Orientation.signs 11 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a5) = box17503_15_gram54_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a28582a5a28582a5a28582a5a28582a5a28584a5 box17503_15_gram54_run0_eq (box17503_15_gram54_run8_eq)

def box17503_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram54_run8 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram54_left : Option (Grid 11) := box17503_15_gram54_leftRows.map Grid.ofRows
theorem box17503_15_gram54_left_eq : splitChild? row17503Orientation.signs box17503_15_gram54_run8 0 0 1 8 (153357695525573) false = box17503_15_gram54_left := by decide +kernel

def box17503_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram54_run8 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram54_right : Option (Grid 11) := box17503_15_gram54_rightRows.map Grid.ofRows
theorem box17503_15_gram54_right_eq : splitChild? row17503Orientation.signs box17503_15_gram54_run8 0 0 1 8 (153357695525573) true = box17503_15_gram54_right := by decide +kernel

theorem box17503_15_gram117_run : box17503_15_gram53_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram53_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram53_right

def box17503_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram53_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram117_left : Option (Grid 11) := box17503_15_gram117_leftRows.map Grid.ofRows
theorem box17503_15_gram117_left_eq : splitChild? row17503Orientation.signs box17503_15_gram53_right 0 0 1 8 (153357695525573) false = box17503_15_gram117_left := by decide +kernel

def box17503_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram53_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram117_right : Option (Grid 11) := box17503_15_gram117_rightRows.map Grid.ofRows
theorem box17503_15_gram117_right_eq : splitChild? row17503Orientation.signs box17503_15_gram53_right 0 0 1 8 (153357695525573) true = box17503_15_gram117_right := by decide +kernel

def box17503_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram117_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram129_run0 : Option (Grid 11) := box17503_15_gram129_run0Rows.map Grid.ofRows
theorem box17503_15_gram129_run0_eq : (box17503_15_gram117_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram129_run0 := by decide +kernel

theorem box17503_15_gram129_run : box17503_15_gram117_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram129_run0 :=
  box17503_15_gram129_run0_eq

def box17503_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_run0 0 0 1 10 (29194608781758) false).map Grid.toRows)
def box17503_15_gram129_left : Option (Grid 11) := box17503_15_gram129_leftRows.map Grid.ofRows
theorem box17503_15_gram129_left_eq : splitChild? row17503Orientation.signs box17503_15_gram129_run0 0 0 1 10 (29194608781758) false = box17503_15_gram129_left := by decide +kernel

def box17503_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_run0 0 0 1 10 (29194608781758) true).map Grid.toRows)
def box17503_15_gram129_right : Option (Grid 11) := box17503_15_gram129_rightRows.map Grid.ofRows
theorem box17503_15_gram129_right_eq : splitChild? row17503Orientation.signs box17503_15_gram129_run0 0 0 1 10 (29194608781758) true = box17503_15_gram129_right := by decide +kernel

theorem box17503_15_gram184_run : box17503_15_gram52_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram52_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram52_right

def box17503_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram52_right 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram184_left : Option (Grid 11) := box17503_15_gram184_leftRows.map Grid.ofRows
theorem box17503_15_gram184_left_eq : splitChild? row17503Orientation.signs box17503_15_gram52_right 0 0 8 10 (-151981013213558) false = box17503_15_gram184_left := by decide +kernel

def box17503_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram52_right 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram184_right : Option (Grid 11) := box17503_15_gram184_rightRows.map Grid.ofRows
theorem box17503_15_gram184_right_eq : splitChild? row17503Orientation.signs box17503_15_gram52_right 0 0 8 10 (-151981013213558) true = box17503_15_gram184_right := by decide +kernel

def box17503_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram184_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285))).map Grid.toRows)
def box17503_15_gram185_run0 : Option (Grid 11) := box17503_15_gram185_run0Rows.map Grid.ofRows
theorem box17503_15_gram185_run0_eq : (box17503_15_gram184_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285)) = box17503_15_gram185_run0 := by decide +kernel

theorem box17503_15_gram185_run : box17503_15_gram184_left.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285) = box17503_15_gram185_run0 :=
  box17503_15_gram185_run0_eq

def box17503_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram185_run0 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram185_left : Option (Grid 11) := box17503_15_gram185_leftRows.map Grid.ofRows
theorem box17503_15_gram185_left_eq : splitChild? row17503Orientation.signs box17503_15_gram185_run0 0 0 1 8 (153357695525573) false = box17503_15_gram185_left := by decide +kernel

def box17503_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram185_run0 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram185_right : Option (Grid 11) := box17503_15_gram185_rightRows.map Grid.ofRows
theorem box17503_15_gram185_right_eq : splitChild? row17503Orientation.signs box17503_15_gram185_run0 0 0 1 8 (153357695525573) true = box17503_15_gram185_right := by decide +kernel

theorem box17503_15_gram186_run : box17503_15_gram185_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram185_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram185_left

def box17503_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram185_left 0 0 1 10 (78309170554478) false).map Grid.toRows)
def box17503_15_gram186_left : Option (Grid 11) := box17503_15_gram186_leftRows.map Grid.ofRows
theorem box17503_15_gram186_left_eq : splitChild? row17503Orientation.signs box17503_15_gram185_left 0 0 1 10 (78309170554478) false = box17503_15_gram186_left := by decide +kernel

def box17503_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram185_left 0 0 1 10 (78309170554478) true).map Grid.toRows)
def box17503_15_gram186_right : Option (Grid 11) := box17503_15_gram186_rightRows.map Grid.ofRows
theorem box17503_15_gram186_right_eq : splitChild? row17503Orientation.signs box17503_15_gram185_left 0 0 1 10 (78309170554478) true = box17503_15_gram186_right := by decide +kernel

def box17503_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram186_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
def box17503_15_gram226_run0 : Option (Grid 11) := box17503_15_gram226_run0Rows.map Grid.ofRows
theorem box17503_15_gram226_run0_eq : (box17503_15_gram186_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_15_gram226_run0 := by decide +kernel

theorem box17503_15_gram226_run : box17503_15_gram186_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_15_gram226_run0 :=
  box17503_15_gram226_run0_eq

def box17503_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram226_run0 0 0 8 10 (-176538294099918) false).map Grid.toRows)
def box17503_15_gram226_left : Option (Grid 11) := box17503_15_gram226_leftRows.map Grid.ofRows
theorem box17503_15_gram226_left_eq : splitChild? row17503Orientation.signs box17503_15_gram226_run0 0 0 8 10 (-176538294099918) false = box17503_15_gram226_left := by decide +kernel

def box17503_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram226_run0 0 0 8 10 (-176538294099918) true).map Grid.toRows)
def box17503_15_gram226_right : Option (Grid 11) := box17503_15_gram226_rightRows.map Grid.ofRows
theorem box17503_15_gram226_right_eq : splitChild? row17503Orientation.signs box17503_15_gram226_run0 0 0 8 10 (-176538294099918) true = box17503_15_gram226_right := by decide +kernel

theorem box17503_15_gram314_run : box17503_15_gram184_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram184_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram184_right

def box17503_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram184_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram314_left : Option (Grid 11) := box17503_15_gram314_leftRows.map Grid.ofRows
theorem box17503_15_gram314_left_eq : splitChild? row17503Orientation.signs box17503_15_gram184_right 0 0 1 8 (153357695525573) false = box17503_15_gram314_left := by decide +kernel

def box17503_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram184_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram314_right : Option (Grid 11) := box17503_15_gram314_rightRows.map Grid.ofRows
theorem box17503_15_gram314_right_eq : splitChild? row17503Orientation.signs box17503_15_gram184_right 0 0 1 8 (153357695525573) true = box17503_15_gram314_right := by decide +kernel

def box17503_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram314_left.bind (run row17503Orientation.signs 4 0x4081403184a14381))).map Grid.toRows)
def box17503_15_gram315_run0 : Option (Grid 11) := box17503_15_gram315_run0Rows.map Grid.ofRows
theorem box17503_15_gram315_run0_eq : (box17503_15_gram314_left.bind (run row17503Orientation.signs 4 0x4081403184a14381)) = box17503_15_gram315_run0 := by decide +kernel

theorem box17503_15_gram315_run : box17503_15_gram314_left.bind (run row17503Orientation.signs 4 0x4081403184a14381) = box17503_15_gram315_run0 :=
  box17503_15_gram315_run0_eq

def box17503_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram315_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
def box17503_15_gram315_left : Option (Grid 11) := box17503_15_gram315_leftRows.map Grid.ofRows
theorem box17503_15_gram315_left_eq : splitChild? row17503Orientation.signs box17503_15_gram315_run0 0 0 1 10 (78309170554478) false = box17503_15_gram315_left := by decide +kernel

def box17503_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram315_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
def box17503_15_gram315_right : Option (Grid 11) := box17503_15_gram315_rightRows.map Grid.ofRows
theorem box17503_15_gram315_right_eq : splitChild? row17503Orientation.signs box17503_15_gram315_run0 0 0 1 10 (78309170554478) true = box17503_15_gram315_right := by decide +kernel

def box17503_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram314_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram370_run0 : Option (Grid 11) := box17503_15_gram370_run0Rows.map Grid.ofRows
theorem box17503_15_gram370_run0_eq : (box17503_15_gram314_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram370_run0 := by decide +kernel

theorem box17503_15_gram370_run : box17503_15_gram314_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram370_run0 :=
  box17503_15_gram370_run0_eq

def box17503_15_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
def box17503_15_gram370_left : Option (Grid 11) := box17503_15_gram370_leftRows.map Grid.ofRows
theorem box17503_15_gram370_left_eq : splitChild? row17503Orientation.signs box17503_15_gram370_run0 0 0 1 10 (78309170554478) false = box17503_15_gram370_left := by decide +kernel

def box17503_15_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
def box17503_15_gram370_right : Option (Grid 11) := box17503_15_gram370_rightRows.map Grid.ofRows
theorem box17503_15_gram370_right_eq : splitChild? row17503Orientation.signs box17503_15_gram370_run0 0 0 1 10 (78309170554478) true = box17503_15_gram370_right := by decide +kernel

theorem box17503_15_gram371_run : box17503_15_gram370_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram370_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram370_left

def box17503_15_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_left 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram371_left : Option (Grid 11) := box17503_15_gram371_leftRows.map Grid.ofRows
theorem box17503_15_gram371_left_eq : splitChild? row17503Orientation.signs box17503_15_gram370_left 0 0 8 10 (-127423732327198) false = box17503_15_gram371_left := by decide +kernel

def box17503_15_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_left 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram371_right : Option (Grid 11) := box17503_15_gram371_rightRows.map Grid.ofRows
theorem box17503_15_gram371_right_eq : splitChild? row17503Orientation.signs box17503_15_gram370_left 0 0 8 10 (-127423732327198) true = box17503_15_gram371_right := by decide +kernel

theorem box17503_15_gram438_run : box17503_15_gram370_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram370_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram370_right

def box17503_15_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_right 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram438_left : Option (Grid 11) := box17503_15_gram438_leftRows.map Grid.ofRows
theorem box17503_15_gram438_left_eq : splitChild? row17503Orientation.signs box17503_15_gram370_right 0 0 8 10 (-127423732327198) false = box17503_15_gram438_left := by decide +kernel

def box17503_15_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram370_right 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram438_right : Option (Grid 11) := box17503_15_gram438_rightRows.map Grid.ofRows
theorem box17503_15_gram438_right_eq : splitChild? row17503Orientation.signs box17503_15_gram370_right 0 0 8 10 (-127423732327198) true = box17503_15_gram438_right := by decide +kernel

def box17503_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram438_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_15_gram439_run0 : Option (Grid 11) := box17503_15_gram439_run0Rows.map Grid.ofRows
theorem box17503_15_gram439_run0_eq : (box17503_15_gram438_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_15_gram439_run0 := by decide +kernel

theorem box17503_15_gram439_run : box17503_15_gram438_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_15_gram439_run0 :=
  box17503_15_gram439_run0_eq

def box17503_15_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram439_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram439_left : Option (Grid 11) := box17503_15_gram439_leftRows.map Grid.ofRows
theorem box17503_15_gram439_left_eq : splitChild? row17503Orientation.signs box17503_15_gram439_run0 0 0 1 8 (177226635255925) false = box17503_15_gram439_left := by decide +kernel

def box17503_15_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram439_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram439_right : Option (Grid 11) := box17503_15_gram439_rightRows.map Grid.ofRows
theorem box17503_15_gram439_right_eq : splitChild? row17503Orientation.signs box17503_15_gram439_run0 0 0 1 8 (177226635255925) true = box17503_15_gram439_right := by decide +kernel

def box17503_15_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram439_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_15_gram440_run0 : Option (Grid 11) := box17503_15_gram440_run0Rows.map Grid.ofRows
theorem box17503_15_gram440_run0_eq : (box17503_15_gram439_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram440_run0 := by decide +kernel

theorem box17503_15_gram440_run : box17503_15_gram439_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram440_run0 :=
  box17503_15_gram440_run0_eq

def box17503_15_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram440_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
def box17503_15_gram440_left : Option (Grid 11) := box17503_15_gram440_leftRows.map Grid.ofRows
theorem box17503_15_gram440_left_eq : splitChild? row17503Orientation.signs box17503_15_gram440_run0 0 0 1 10 (90587810997658) false = box17503_15_gram440_left := by decide +kernel

def box17503_15_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram440_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
def box17503_15_gram440_right : Option (Grid 11) := box17503_15_gram440_rightRows.map Grid.ofRows
theorem box17503_15_gram440_right_eq : splitChild? row17503Orientation.signs box17503_15_gram440_run0 0 0 1 10 (90587810997658) true = box17503_15_gram440_right := by decide +kernel

theorem box17503_15_gram482_run : box17503_15_gram438_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram438_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram438_right

def box17503_15_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram438_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram482_left : Option (Grid 11) := box17503_15_gram482_leftRows.map Grid.ofRows
theorem box17503_15_gram482_left_eq : splitChild? row17503Orientation.signs box17503_15_gram438_right 0 0 1 8 (177226635255925) false = box17503_15_gram482_left := by decide +kernel

def box17503_15_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram438_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram482_right : Option (Grid 11) := box17503_15_gram482_rightRows.map Grid.ofRows
theorem box17503_15_gram482_right_eq : splitChild? row17503Orientation.signs box17503_15_gram438_right 0 0 1 8 (177226635255925) true = box17503_15_gram482_right := by decide +kernel

def box17503_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram482_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram510_run0 : Option (Grid 11) := box17503_15_gram510_run0Rows.map Grid.ofRows
theorem box17503_15_gram510_run0_eq : (box17503_15_gram482_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram510_run0 := by decide +kernel

theorem box17503_15_gram510_run : box17503_15_gram482_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram510_run0 :=
  box17503_15_gram510_run0_eq

def box17503_15_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram510_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
def box17503_15_gram510_left : Option (Grid 11) := box17503_15_gram510_leftRows.map Grid.ofRows
theorem box17503_15_gram510_left_eq : splitChild? row17503Orientation.signs box17503_15_gram510_run0 0 0 1 10 (90587810997658) false = box17503_15_gram510_left := by decide +kernel

def box17503_15_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram510_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
def box17503_15_gram510_right : Option (Grid 11) := box17503_15_gram510_rightRows.map Grid.ofRows
theorem box17503_15_gram510_right_eq : splitChild? row17503Orientation.signs box17503_15_gram510_run0 0 0 1 10 (90587810997658) true = box17503_15_gram510_right := by decide +kernel

def box17503_15_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram510_right.bind (run row17503Orientation.signs 6 0x904191a891a451a440a1a081))).map Grid.toRows)
def box17503_15_gram530_run0 : Option (Grid 11) := box17503_15_gram530_run0Rows.map Grid.ofRows
theorem box17503_15_gram530_run0_eq : (box17503_15_gram510_right.bind (run row17503Orientation.signs 6 0x904191a891a451a440a1a081)) = box17503_15_gram530_run0 := by decide +kernel

theorem box17503_15_gram530_run : box17503_15_gram510_right.bind (run row17503Orientation.signs 6 0x904191a891a451a440a1a081) = box17503_15_gram530_run0 :=
  box17503_15_gram530_run0_eq

def box17503_15_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram530_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
def box17503_15_gram530_left : Option (Grid 11) := box17503_15_gram530_leftRows.map Grid.ofRows
theorem box17503_15_gram530_left_eq : splitChild? row17503Orientation.signs box17503_15_gram530_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram530_left := by decide +kernel

def box17503_15_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram530_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
def box17503_15_gram530_right : Option (Grid 11) := box17503_15_gram530_rightRows.map Grid.ofRows
theorem box17503_15_gram530_right_eq : splitChild? row17503Orientation.signs box17503_15_gram530_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram530_right := by decide +kernel

theorem box17503_15_gram555_run : box17503_15_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1_right

def box17503_15_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1_right 0 0 1 8 (105619816064869) false).map Grid.toRows)
def box17503_15_gram555_left : Option (Grid 11) := box17503_15_gram555_leftRows.map Grid.ofRows
theorem box17503_15_gram555_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1_right 0 0 1 8 (105619816064869) false = box17503_15_gram555_left := by decide +kernel

def box17503_15_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1_right 0 0 1 8 (105619816064869) true).map Grid.toRows)
def box17503_15_gram555_right : Option (Grid 11) := box17503_15_gram555_rightRows.map Grid.ofRows
theorem box17503_15_gram555_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1_right 0 0 1 8 (105619816064869) true = box17503_15_gram555_right := by decide +kernel

theorem box17503_15_gram563_run : box17503_15_gram555_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram555_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram555_right

def box17503_15_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram555_right 0 0 1 10 (53751889668118) false).map Grid.toRows)
def box17503_15_gram563_left : Option (Grid 11) := box17503_15_gram563_leftRows.map Grid.ofRows
theorem box17503_15_gram563_left_eq : splitChild? row17503Orientation.signs box17503_15_gram555_right 0 0 1 10 (53751889668118) false = box17503_15_gram563_left := by decide +kernel

def box17503_15_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram555_right 0 0 1 10 (53751889668118) true).map Grid.toRows)
def box17503_15_gram563_right : Option (Grid 11) := box17503_15_gram563_rightRows.map Grid.ofRows
theorem box17503_15_gram563_right_eq : splitChild? row17503Orientation.signs box17503_15_gram555_right 0 0 1 10 (53751889668118) true = box17503_15_gram563_right := by decide +kernel

theorem box17503_15_gram589_run : box17503_15_gram563_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram563_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram563_right

def box17503_15_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram563_right 0 0 8 10 (-53751889668118) false).map Grid.toRows)
def box17503_15_gram589_left : Option (Grid 11) := box17503_15_gram589_leftRows.map Grid.ofRows
theorem box17503_15_gram589_left_eq : splitChild? row17503Orientation.signs box17503_15_gram563_right 0 0 8 10 (-53751889668118) false = box17503_15_gram589_left := by decide +kernel

def box17503_15_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram563_right 0 0 8 10 (-53751889668118) true).map Grid.toRows)
def box17503_15_gram589_right : Option (Grid 11) := box17503_15_gram589_rightRows.map Grid.ofRows
theorem box17503_15_gram589_right_eq : splitChild? row17503Orientation.signs box17503_15_gram563_right 0 0 8 10 (-53751889668118) true = box17503_15_gram589_right := by decide +kernel

theorem box17503_15_gram590_run : box17503_15_gram589_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram589_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram589_left

def box17503_15_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram589_left 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram590_left : Option (Grid 11) := box17503_15_gram590_leftRows.map Grid.ofRows
theorem box17503_15_gram590_left_eq : splitChild? row17503Orientation.signs box17503_15_gram589_left 0 0 1 8 (153357695525573) false = box17503_15_gram590_left := by decide +kernel

def box17503_15_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram589_left 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram590_right : Option (Grid 11) := box17503_15_gram590_rightRows.map Grid.ofRows
theorem box17503_15_gram590_right_eq : splitChild? row17503Orientation.signs box17503_15_gram589_left 0 0 1 8 (153357695525573) true = box17503_15_gram590_right := by decide +kernel

def box17503_15_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram590_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram616_run0 : Option (Grid 11) := box17503_15_gram616_run0Rows.map Grid.ofRows
theorem box17503_15_gram616_run0_eq : (box17503_15_gram590_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram616_run0 := by decide +kernel

theorem box17503_15_gram616_run : box17503_15_gram590_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram616_run0 :=
  box17503_15_gram616_run0_eq

def box17503_15_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram616_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
def box17503_15_gram616_left : Option (Grid 11) := box17503_15_gram616_leftRows.map Grid.ofRows
theorem box17503_15_gram616_left_eq : splitChild? row17503Orientation.signs box17503_15_gram616_run0 0 0 1 10 (78309170554478) false = box17503_15_gram616_left := by decide +kernel

def box17503_15_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram616_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
def box17503_15_gram616_right : Option (Grid 11) := box17503_15_gram616_rightRows.map Grid.ofRows
theorem box17503_15_gram616_right_eq : splitChild? row17503Orientation.signs box17503_15_gram616_run0 0 0 1 10 (78309170554478) true = box17503_15_gram616_right := by decide +kernel

def box17503_15_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram616_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_15_gram617_run0 : Option (Grid 11) := box17503_15_gram617_run0Rows.map Grid.ofRows
theorem box17503_15_gram617_run0_eq : (box17503_15_gram616_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram617_run0 := by decide +kernel

theorem box17503_15_gram617_run : box17503_15_gram616_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram617_run0 :=
  box17503_15_gram617_run0_eq

def box17503_15_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram617_left : Option (Grid 11) := box17503_15_gram617_leftRows.map Grid.ofRows
theorem box17503_15_gram617_left_eq : splitChild? row17503Orientation.signs box17503_15_gram617_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram617_left := by decide +kernel

def box17503_15_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram617_right : Option (Grid 11) := box17503_15_gram617_rightRows.map Grid.ofRows
theorem box17503_15_gram617_right_eq : splitChild? row17503Orientation.signs box17503_15_gram617_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram617_right := by decide +kernel

def box17503_15_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram616_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_15_gram660_run0 : Option (Grid 11) := box17503_15_gram660_run0Rows.map Grid.ofRows
theorem box17503_15_gram660_run0_eq : (box17503_15_gram616_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram660_run0 := by decide +kernel

theorem box17503_15_gram660_run : box17503_15_gram616_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram660_run0 :=
  box17503_15_gram660_run0_eq

def box17503_15_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram660_left : Option (Grid 11) := box17503_15_gram660_leftRows.map Grid.ofRows
theorem box17503_15_gram660_left_eq : splitChild? row17503Orientation.signs box17503_15_gram660_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram660_left := by decide +kernel

def box17503_15_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram660_right : Option (Grid 11) := box17503_15_gram660_rightRows.map Grid.ofRows
theorem box17503_15_gram660_right_eq : splitChild? row17503Orientation.signs box17503_15_gram660_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram660_right := by decide +kernel

theorem box17503_15_gram661_run : box17503_15_gram660_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram660_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram660_left

def box17503_15_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram661_left : Option (Grid 11) := box17503_15_gram661_leftRows.map Grid.ofRows
theorem box17503_15_gram661_left_eq : splitChild? row17503Orientation.signs box17503_15_gram660_left 0 0 1 8 (177226635255925) false = box17503_15_gram661_left := by decide +kernel

def box17503_15_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram661_right : Option (Grid 11) := box17503_15_gram661_rightRows.map Grid.ofRows
theorem box17503_15_gram661_right_eq : splitChild? row17503Orientation.signs box17503_15_gram660_left 0 0 1 8 (177226635255925) true = box17503_15_gram661_right := by decide +kernel

def box17503_15_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram661_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram679_run0 : Option (Grid 11) := box17503_15_gram679_run0Rows.map Grid.ofRows
theorem box17503_15_gram679_run0_eq : (box17503_15_gram661_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram679_run0 := by decide +kernel

theorem box17503_15_gram679_run : box17503_15_gram661_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram679_run0 :=
  box17503_15_gram679_run0_eq

def box17503_15_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram679_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
def box17503_15_gram679_left : Option (Grid 11) := box17503_15_gram679_leftRows.map Grid.ofRows
theorem box17503_15_gram679_left_eq : splitChild? row17503Orientation.signs box17503_15_gram679_run0 0 0 1 10 (90587810997658) false = box17503_15_gram679_left := by decide +kernel

def box17503_15_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram679_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
def box17503_15_gram679_right : Option (Grid 11) := box17503_15_gram679_rightRows.map Grid.ofRows
theorem box17503_15_gram679_right_eq : splitChild? row17503Orientation.signs box17503_15_gram679_run0 0 0 1 10 (90587810997658) true = box17503_15_gram679_right := by decide +kernel

theorem box17503_15_gram722_run : box17503_15_gram660_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram660_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram660_right

def box17503_15_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram722_left : Option (Grid 11) := box17503_15_gram722_leftRows.map Grid.ofRows
theorem box17503_15_gram722_left_eq : splitChild? row17503Orientation.signs box17503_15_gram660_right 0 0 1 8 (177226635255925) false = box17503_15_gram722_left := by decide +kernel

def box17503_15_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram660_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram722_right : Option (Grid 11) := box17503_15_gram722_rightRows.map Grid.ofRows
theorem box17503_15_gram722_right_eq : splitChild? row17503Orientation.signs box17503_15_gram660_right 0 0 1 8 (177226635255925) true = box17503_15_gram722_right := by decide +kernel

theorem box17503_15_gram761_run : box17503_15_gram589_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram589_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram589_right

def box17503_15_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram589_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram761_left : Option (Grid 11) := box17503_15_gram761_leftRows.map Grid.ofRows
theorem box17503_15_gram761_left_eq : splitChild? row17503Orientation.signs box17503_15_gram589_right 0 0 1 8 (153357695525573) false = box17503_15_gram761_left := by decide +kernel

def box17503_15_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram589_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram761_right : Option (Grid 11) := box17503_15_gram761_rightRows.map Grid.ofRows
theorem box17503_15_gram761_right_eq : splitChild? row17503Orientation.signs box17503_15_gram589_right 0 0 1 8 (153357695525573) true = box17503_15_gram761_right := by decide +kernel

def box17503_15_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram761_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram771_run0 : Option (Grid 11) := box17503_15_gram771_run0Rows.map Grid.ofRows
theorem box17503_15_gram771_run0_eq : (box17503_15_gram761_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram771_run0 := by decide +kernel

theorem box17503_15_gram771_run : box17503_15_gram761_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram771_run0 :=
  box17503_15_gram771_run0_eq

def box17503_15_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram771_run0 0 0 1 10 (78309170554478) false).map Grid.toRows)
def box17503_15_gram771_left : Option (Grid 11) := box17503_15_gram771_leftRows.map Grid.ofRows
theorem box17503_15_gram771_left_eq : splitChild? row17503Orientation.signs box17503_15_gram771_run0 0 0 1 10 (78309170554478) false = box17503_15_gram771_left := by decide +kernel

def box17503_15_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram771_run0 0 0 1 10 (78309170554478) true).map Grid.toRows)
def box17503_15_gram771_right : Option (Grid 11) := box17503_15_gram771_rightRows.map Grid.ofRows
theorem box17503_15_gram771_right_eq : splitChild? row17503Orientation.signs box17503_15_gram771_run0 0 0 1 10 (78309170554478) true = box17503_15_gram771_right := by decide +kernel

def box17503_15_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram771_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_15_gram781_run0 : Option (Grid 11) := box17503_15_gram781_run0Rows.map Grid.ofRows
theorem box17503_15_gram781_run0_eq : (box17503_15_gram771_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram781_run0 := by decide +kernel

theorem box17503_15_gram781_run : box17503_15_gram771_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram781_run0 :=
  box17503_15_gram781_run0_eq

def box17503_15_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram781_run0 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram781_left : Option (Grid 11) := box17503_15_gram781_leftRows.map Grid.ofRows
theorem box17503_15_gram781_left_eq : splitChild? row17503Orientation.signs box17503_15_gram781_run0 0 0 8 10 (-29194608781758) false = box17503_15_gram781_left := by decide +kernel

def box17503_15_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram781_run0 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram781_right : Option (Grid 11) := box17503_15_gram781_rightRows.map Grid.ofRows
theorem box17503_15_gram781_right_eq : splitChild? row17503Orientation.signs box17503_15_gram781_run0 0 0 8 10 (-29194608781758) true = box17503_15_gram781_right := by decide +kernel

theorem box17503_15_gram782_run : box17503_15_gram781_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram781_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram781_left

def box17503_15_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram781_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram782_left : Option (Grid 11) := box17503_15_gram782_leftRows.map Grid.ofRows
theorem box17503_15_gram782_left_eq : splitChild? row17503Orientation.signs box17503_15_gram781_left 0 0 1 8 (177226635255925) false = box17503_15_gram782_left := by decide +kernel

def box17503_15_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram781_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram782_right : Option (Grid 11) := box17503_15_gram782_rightRows.map Grid.ofRows
theorem box17503_15_gram782_right_eq : splitChild? row17503Orientation.signs box17503_15_gram781_left 0 0 1 8 (177226635255925) true = box17503_15_gram782_right := by decide +kernel

def box17503_15_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram782_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram788_run0 : Option (Grid 11) := box17503_15_gram788_run0Rows.map Grid.ofRows
theorem box17503_15_gram788_run0_eq : (box17503_15_gram782_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram788_run0 := by decide +kernel

theorem box17503_15_gram788_run : box17503_15_gram782_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram788_run0 :=
  box17503_15_gram788_run0_eq

def box17503_15_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram788_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
def box17503_15_gram788_left : Option (Grid 11) := box17503_15_gram788_leftRows.map Grid.ofRows
theorem box17503_15_gram788_left_eq : splitChild? row17503Orientation.signs box17503_15_gram788_run0 0 0 1 10 (90587810997658) false = box17503_15_gram788_left := by decide +kernel

def box17503_15_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram788_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
def box17503_15_gram788_right : Option (Grid 11) := box17503_15_gram788_rightRows.map Grid.ofRows
theorem box17503_15_gram788_right_eq : splitChild? row17503Orientation.signs box17503_15_gram788_run0 0 0 1 10 (90587810997658) true = box17503_15_gram788_right := by decide +kernel

def box17503_15_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_15_gram836_run0 : Option (Grid 11) := box17503_15_gram836_run0Rows.map Grid.ofRows
theorem box17503_15_gram836_run0_eq : (box17503_15_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_15_gram836_run0 := by decide +kernel

theorem box17503_15_gram836_run : box17503_15_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_15_gram836_run0 :=
  box17503_15_gram836_run0_eq

def box17503_15_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram836_run0 0 0 8 10 (-102866451440838) false).map Grid.toRows)
def box17503_15_gram836_left : Option (Grid 11) := box17503_15_gram836_leftRows.map Grid.ofRows
theorem box17503_15_gram836_left_eq : splitChild? row17503Orientation.signs box17503_15_gram836_run0 0 0 8 10 (-102866451440838) false = box17503_15_gram836_left := by decide +kernel

def box17503_15_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram836_run0 0 0 8 10 (-102866451440838) true).map Grid.toRows)
def box17503_15_gram836_right : Option (Grid 11) := box17503_15_gram836_rightRows.map Grid.ofRows
theorem box17503_15_gram836_right_eq : splitChild? row17503Orientation.signs box17503_15_gram836_run0 0 0 8 10 (-102866451440838) true = box17503_15_gram836_right := by decide +kernel

def box17503_15_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram836_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_15_gram837_run0 : Option (Grid 11) := box17503_15_gram837_run0Rows.map Grid.ofRows
theorem box17503_15_gram837_run0_eq : (box17503_15_gram836_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_15_gram837_run0 := by decide +kernel

theorem box17503_15_gram837_run : box17503_15_gram836_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_15_gram837_run0 :=
  box17503_15_gram837_run0_eq

def box17503_15_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_run0 0 0 1 8 (105619816064869) false).map Grid.toRows)
def box17503_15_gram837_left : Option (Grid 11) := box17503_15_gram837_leftRows.map Grid.ofRows
theorem box17503_15_gram837_left_eq : splitChild? row17503Orientation.signs box17503_15_gram837_run0 0 0 1 8 (105619816064869) false = box17503_15_gram837_left := by decide +kernel

def box17503_15_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_run0 0 0 1 8 (105619816064869) true).map Grid.toRows)
def box17503_15_gram837_right : Option (Grid 11) := box17503_15_gram837_rightRows.map Grid.ofRows
theorem box17503_15_gram837_right_eq : splitChild? row17503Orientation.signs box17503_15_gram837_run0 0 0 1 8 (105619816064869) true = box17503_15_gram837_right := by decide +kernel

theorem box17503_15_gram838_run : box17503_15_gram837_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram837_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram837_left

def box17503_15_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_left 0 0 1 10 (151981013213558) false).map Grid.toRows)
def box17503_15_gram838_left : Option (Grid 11) := box17503_15_gram838_leftRows.map Grid.ofRows
theorem box17503_15_gram838_left_eq : splitChild? row17503Orientation.signs box17503_15_gram837_left 0 0 1 10 (151981013213558) false = box17503_15_gram838_left := by decide +kernel

def box17503_15_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_left 0 0 1 10 (151981013213558) true).map Grid.toRows)
def box17503_15_gram838_right : Option (Grid 11) := box17503_15_gram838_rightRows.map Grid.ofRows
theorem box17503_15_gram838_right_eq : splitChild? row17503Orientation.signs box17503_15_gram837_left 0 0 1 10 (151981013213558) true = box17503_15_gram838_right := by decide +kernel

theorem box17503_15_gram839_run : box17503_15_gram838_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram838_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram838_left

def box17503_15_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram838_left 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram839_left : Option (Grid 11) := box17503_15_gram839_leftRows.map Grid.ofRows
theorem box17503_15_gram839_left_eq : splitChild? row17503Orientation.signs box17503_15_gram838_left 0 0 8 10 (-151981013213558) false = box17503_15_gram839_left := by decide +kernel

def box17503_15_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram838_left 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram839_right : Option (Grid 11) := box17503_15_gram839_rightRows.map Grid.ofRows
theorem box17503_15_gram839_right_eq : splitChild? row17503Orientation.signs box17503_15_gram838_left 0 0 8 10 (-151981013213558) true = box17503_15_gram839_right := by decide +kernel

theorem box17503_15_gram869_run : box17503_15_gram839_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram839_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram839_right

def box17503_15_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram839_right 0 0 1 8 (57881936604164) false).map Grid.toRows)
def box17503_15_gram869_left : Option (Grid 11) := box17503_15_gram869_leftRows.map Grid.ofRows
theorem box17503_15_gram869_left_eq : splitChild? row17503Orientation.signs box17503_15_gram839_right 0 0 1 8 (57881936604164) false = box17503_15_gram869_left := by decide +kernel

def box17503_15_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram839_right 0 0 1 8 (57881936604164) true).map Grid.toRows)
def box17503_15_gram869_right : Option (Grid 11) := box17503_15_gram869_rightRows.map Grid.ofRows
theorem box17503_15_gram869_right_eq : splitChild? row17503Orientation.signs box17503_15_gram839_right 0 0 1 8 (57881936604164) true = box17503_15_gram869_right := by decide +kernel

def box17503_15_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram838_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_15_gram930_run0 : Option (Grid 11) := box17503_15_gram930_run0Rows.map Grid.ofRows
theorem box17503_15_gram930_run0_eq : (box17503_15_gram838_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram930_run0 := by decide +kernel

theorem box17503_15_gram930_run : box17503_15_gram838_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram930_run0 :=
  box17503_15_gram930_run0_eq

def box17503_15_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram930_run0 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram930_left : Option (Grid 11) := box17503_15_gram930_leftRows.map Grid.ofRows
theorem box17503_15_gram930_left_eq : splitChild? row17503Orientation.signs box17503_15_gram930_run0 0 0 8 10 (-151981013213558) false = box17503_15_gram930_left := by decide +kernel

def box17503_15_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram930_run0 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram930_right : Option (Grid 11) := box17503_15_gram930_rightRows.map Grid.ofRows
theorem box17503_15_gram930_right_eq : splitChild? row17503Orientation.signs box17503_15_gram930_run0 0 0 8 10 (-151981013213558) true = box17503_15_gram930_right := by decide +kernel

theorem box17503_15_gram946_run : box17503_15_gram930_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram930_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram930_right

def box17503_15_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram930_right 0 0 1 8 (57881936604164) false).map Grid.toRows)
def box17503_15_gram946_left : Option (Grid 11) := box17503_15_gram946_leftRows.map Grid.ofRows
theorem box17503_15_gram946_left_eq : splitChild? row17503Orientation.signs box17503_15_gram930_right 0 0 1 8 (57881936604164) false = box17503_15_gram946_left := by decide +kernel

def box17503_15_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram930_right 0 0 1 8 (57881936604164) true).map Grid.toRows)
def box17503_15_gram946_right : Option (Grid 11) := box17503_15_gram946_rightRows.map Grid.ofRows
theorem box17503_15_gram946_right_eq : splitChild? row17503Orientation.signs box17503_15_gram930_right 0 0 1 8 (57881936604164) true = box17503_15_gram946_right := by decide +kernel

theorem box17503_15_gram960_run : box17503_15_gram946_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram946_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram946_right

def box17503_15_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram946_right 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram960_left : Option (Grid 11) := box17503_15_gram960_leftRows.map Grid.ofRows
theorem box17503_15_gram960_left_eq : splitChild? row17503Orientation.signs box17503_15_gram946_right 0 0 1 10 (176538294099918) false = box17503_15_gram960_left := by decide +kernel

def box17503_15_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram946_right 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram960_right : Option (Grid 11) := box17503_15_gram960_rightRows.map Grid.ofRows
theorem box17503_15_gram960_right_eq : splitChild? row17503Orientation.signs box17503_15_gram946_right 0 0 1 10 (176538294099918) true = box17503_15_gram960_right := by decide +kernel

theorem box17503_15_gram1017_run : box17503_15_gram837_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram837_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram837_right

def box17503_15_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_right 0 0 1 10 (151981013213558) false).map Grid.toRows)
def box17503_15_gram1017_left : Option (Grid 11) := box17503_15_gram1017_leftRows.map Grid.ofRows
theorem box17503_15_gram1017_left_eq : splitChild? row17503Orientation.signs box17503_15_gram837_right 0 0 1 10 (151981013213558) false = box17503_15_gram1017_left := by decide +kernel

def box17503_15_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram837_right 0 0 1 10 (151981013213558) true).map Grid.toRows)
def box17503_15_gram1017_right : Option (Grid 11) := box17503_15_gram1017_rightRows.map Grid.ofRows
theorem box17503_15_gram1017_right_eq : splitChild? row17503Orientation.signs box17503_15_gram837_right 0 0 1 10 (151981013213558) true = box17503_15_gram1017_right := by decide +kernel

theorem box17503_15_gram1018_run : box17503_15_gram1017_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1017_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1017_left

def box17503_15_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1017_left 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram1018_left : Option (Grid 11) := box17503_15_gram1018_leftRows.map Grid.ofRows
theorem box17503_15_gram1018_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1017_left 0 0 8 10 (-151981013213558) false = box17503_15_gram1018_left := by decide +kernel

def box17503_15_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1017_left 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram1018_right : Option (Grid 11) := box17503_15_gram1018_rightRows.map Grid.ofRows
theorem box17503_15_gram1018_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1017_left 0 0 8 10 (-151981013213558) true = box17503_15_gram1018_right := by decide +kernel

def box17503_15_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1018_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
def box17503_15_gram1019_run0 : Option (Grid 11) := box17503_15_gram1019_run0Rows.map Grid.ofRows
theorem box17503_15_gram1019_run0_eq : (box17503_15_gram1018_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_15_gram1019_run0 := by decide +kernel

theorem box17503_15_gram1019_run : box17503_15_gram1018_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_15_gram1019_run0 :=
  box17503_15_gram1019_run0_eq

def box17503_15_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1019_run0 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram1019_left : Option (Grid 11) := box17503_15_gram1019_leftRows.map Grid.ofRows
theorem box17503_15_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1019_run0 0 0 1 8 (153357695525573) false = box17503_15_gram1019_left := by decide +kernel

def box17503_15_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1019_run0 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram1019_right : Option (Grid 11) := box17503_15_gram1019_rightRows.map Grid.ofRows
theorem box17503_15_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1019_run0 0 0 1 8 (153357695525573) true = box17503_15_gram1019_right := by decide +kernel

theorem box17503_15_gram1020_run : box17503_15_gram1019_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1019_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1019_left

def box17503_15_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1019_left 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1020_left : Option (Grid 11) := box17503_15_gram1020_leftRows.map Grid.ofRows
theorem box17503_15_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1019_left 0 0 1 10 (127423732327198) false = box17503_15_gram1020_left := by decide +kernel

def box17503_15_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1019_left 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1020_right : Option (Grid 11) := box17503_15_gram1020_rightRows.map Grid.ofRows
theorem box17503_15_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1019_left 0 0 1 10 (127423732327198) true = box17503_15_gram1020_right := by decide +kernel

theorem box17503_15_gram1064_run : box17503_15_gram1018_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1018_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1018_right

def box17503_15_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1018_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram1064_left : Option (Grid 11) := box17503_15_gram1064_leftRows.map Grid.ofRows
theorem box17503_15_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1018_right 0 0 1 8 (153357695525573) false = box17503_15_gram1064_left := by decide +kernel

def box17503_15_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1018_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram1064_right : Option (Grid 11) := box17503_15_gram1064_rightRows.map Grid.ofRows
theorem box17503_15_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1018_right 0 0 1 8 (153357695525573) true = box17503_15_gram1064_right := by decide +kernel

theorem box17503_15_gram1065_run : box17503_15_gram1064_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1064_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1064_left

def box17503_15_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1064_left 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1065_left : Option (Grid 11) := box17503_15_gram1065_leftRows.map Grid.ofRows
theorem box17503_15_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1064_left 0 0 1 10 (127423732327198) false = box17503_15_gram1065_left := by decide +kernel

def box17503_15_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1064_left 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1065_right : Option (Grid 11) := box17503_15_gram1065_rightRows.map Grid.ofRows
theorem box17503_15_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1064_left 0 0 1 10 (127423732327198) true = box17503_15_gram1065_right := by decide +kernel

theorem box17503_15_gram1066_run : box17503_15_gram1065_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1065_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1065_left

def box17503_15_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1065_left 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram1066_left : Option (Grid 11) := box17503_15_gram1066_leftRows.map Grid.ofRows
theorem box17503_15_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1065_left 0 0 8 10 (-127423732327198) false = box17503_15_gram1066_left := by decide +kernel

def box17503_15_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1065_left 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram1066_right : Option (Grid 11) := box17503_15_gram1066_rightRows.map Grid.ofRows
theorem box17503_15_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1065_left 0 0 8 10 (-127423732327198) true = box17503_15_gram1066_right := by decide +kernel

def box17503_15_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1065_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_15_gram1133_run0 : Option (Grid 11) := box17503_15_gram1133_run0Rows.map Grid.ofRows
theorem box17503_15_gram1133_run0_eq : (box17503_15_gram1065_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1133_run0 := by decide +kernel

theorem box17503_15_gram1133_run : box17503_15_gram1065_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1133_run0 :=
  box17503_15_gram1133_run0_eq

def box17503_15_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1133_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram1133_left : Option (Grid 11) := box17503_15_gram1133_leftRows.map Grid.ofRows
theorem box17503_15_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1133_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram1133_left := by decide +kernel

def box17503_15_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1133_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram1133_right : Option (Grid 11) := box17503_15_gram1133_rightRows.map Grid.ofRows
theorem box17503_15_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1133_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram1133_right := by decide +kernel

theorem box17503_15_gram1165_run : box17503_15_gram1133_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1133_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1133_right

def box17503_15_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1133_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
def box17503_15_gram1165_left : Option (Grid 11) := box17503_15_gram1165_leftRows.map Grid.ofRows
theorem box17503_15_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1133_right 0 0 1 8 (129488755795221) false = box17503_15_gram1165_left := by decide +kernel

def box17503_15_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1133_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
def box17503_15_gram1165_right : Option (Grid 11) := box17503_15_gram1165_rightRows.map Grid.ofRows
theorem box17503_15_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1133_right 0 0 1 8 (129488755795221) true = box17503_15_gram1165_right := by decide +kernel

def box17503_15_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1064_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram1208_run0 : Option (Grid 11) := box17503_15_gram1208_run0Rows.map Grid.ofRows
theorem box17503_15_gram1208_run0_eq : (box17503_15_gram1064_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram1208_run0 := by decide +kernel

theorem box17503_15_gram1208_run : box17503_15_gram1064_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram1208_run0 :=
  box17503_15_gram1208_run0_eq

def box17503_15_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1208_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1208_left : Option (Grid 11) := box17503_15_gram1208_leftRows.map Grid.ofRows
theorem box17503_15_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1208_run0 0 0 1 10 (127423732327198) false = box17503_15_gram1208_left := by decide +kernel

def box17503_15_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1208_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1208_right : Option (Grid 11) := box17503_15_gram1208_rightRows.map Grid.ofRows
theorem box17503_15_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1208_run0 0 0 1 10 (127423732327198) true = box17503_15_gram1208_right := by decide +kernel

theorem box17503_15_gram1209_run : box17503_15_gram1208_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1208_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1208_left

def box17503_15_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1208_left 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram1209_left : Option (Grid 11) := box17503_15_gram1209_leftRows.map Grid.ofRows
theorem box17503_15_gram1209_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1208_left 0 0 8 10 (-127423732327198) false = box17503_15_gram1209_left := by decide +kernel

def box17503_15_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1208_left 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram1209_right : Option (Grid 11) := box17503_15_gram1209_rightRows.map Grid.ofRows
theorem box17503_15_gram1209_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1208_left 0 0 8 10 (-127423732327198) true = box17503_15_gram1209_right := by decide +kernel

theorem box17503_15_gram1231_run : box17503_15_gram1209_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1209_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1209_right

def box17503_15_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1209_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram1231_left : Option (Grid 11) := box17503_15_gram1231_leftRows.map Grid.ofRows
theorem box17503_15_gram1231_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1209_right 0 0 1 8 (177226635255925) false = box17503_15_gram1231_left := by decide +kernel

def box17503_15_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1209_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram1231_right : Option (Grid 11) := box17503_15_gram1231_rightRows.map Grid.ofRows
theorem box17503_15_gram1231_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1209_right 0 0 1 8 (177226635255925) true = box17503_15_gram1231_right := by decide +kernel

def box17503_15_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1231_left.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
def box17503_15_gram1232_run0 : Option (Grid 11) := box17503_15_gram1232_run0Rows.map Grid.ofRows
theorem box17503_15_gram1232_run0_eq : (box17503_15_gram1231_left.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram1232_run0 := by decide +kernel

theorem box17503_15_gram1232_run : box17503_15_gram1231_left.bind (run row17503Orientation.signs 1 0x9381) = box17503_15_gram1232_run0 :=
  box17503_15_gram1232_run0_eq

def box17503_15_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1232_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram1232_left : Option (Grid 11) := box17503_15_gram1232_leftRows.map Grid.ofRows
theorem box17503_15_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1232_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1232_left := by decide +kernel

def box17503_15_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1232_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram1232_right : Option (Grid 11) := box17503_15_gram1232_rightRows.map Grid.ofRows
theorem box17503_15_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1232_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1232_right := by decide +kernel

def box17503_15_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1017_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_15_gram1329_run0 : Option (Grid 11) := box17503_15_gram1329_run0Rows.map Grid.ofRows
theorem box17503_15_gram1329_run0_eq : (box17503_15_gram1017_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_15_gram1329_run0 := by decide +kernel

theorem box17503_15_gram1329_run : box17503_15_gram1017_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_15_gram1329_run0 :=
  box17503_15_gram1329_run0_eq

def box17503_15_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1329_run0 0 0 8 10 (-151981013213558) false).map Grid.toRows)
def box17503_15_gram1329_left : Option (Grid 11) := box17503_15_gram1329_leftRows.map Grid.ofRows
theorem box17503_15_gram1329_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1329_run0 0 0 8 10 (-151981013213558) false = box17503_15_gram1329_left := by decide +kernel

def box17503_15_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1329_run0 0 0 8 10 (-151981013213558) true).map Grid.toRows)
def box17503_15_gram1329_right : Option (Grid 11) := box17503_15_gram1329_rightRows.map Grid.ofRows
theorem box17503_15_gram1329_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1329_run0 0 0 8 10 (-151981013213558) true = box17503_15_gram1329_right := by decide +kernel

def box17503_15_gram1331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1329_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_15_gram1331_run0 : Option (Grid 11) := box17503_15_gram1331_run0Rows.map Grid.ofRows
theorem box17503_15_gram1331_run0_eq : (box17503_15_gram1329_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram1331_run0 := by decide +kernel

theorem box17503_15_gram1331_run : box17503_15_gram1329_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_15_gram1331_run0 :=
  box17503_15_gram1331_run0_eq

def box17503_15_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1331_run0 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram1331_left : Option (Grid 11) := box17503_15_gram1331_leftRows.map Grid.ofRows
theorem box17503_15_gram1331_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1331_run0 0 0 1 8 (153357695525573) false = box17503_15_gram1331_left := by decide +kernel

def box17503_15_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1331_run0 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram1331_right : Option (Grid 11) := box17503_15_gram1331_rightRows.map Grid.ofRows
theorem box17503_15_gram1331_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1331_run0 0 0 1 8 (153357695525573) true = box17503_15_gram1331_right := by decide +kernel

theorem box17503_15_gram1332_run : box17503_15_gram1331_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1331_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1331_left

def box17503_15_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1331_left 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram1332_left : Option (Grid 11) := box17503_15_gram1332_leftRows.map Grid.ofRows
theorem box17503_15_gram1332_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1331_left 0 0 1 10 (176538294099918) false = box17503_15_gram1332_left := by decide +kernel

def box17503_15_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1331_left 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram1332_right : Option (Grid 11) := box17503_15_gram1332_rightRows.map Grid.ofRows
theorem box17503_15_gram1332_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1331_left 0 0 1 10 (176538294099918) true = box17503_15_gram1332_right := by decide +kernel

def box17503_15_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1332_left.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
def box17503_15_gram1333_run0 : Option (Grid 11) := box17503_15_gram1333_run0Rows.map Grid.ofRows
theorem box17503_15_gram1333_run0_eq : (box17503_15_gram1332_left.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_15_gram1333_run0 := by decide +kernel

theorem box17503_15_gram1333_run : box17503_15_gram1332_left.bind (run row17503Orientation.signs 2 0x91a4a981) = box17503_15_gram1333_run0 :=
  box17503_15_gram1333_run0_eq

def box17503_15_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1333_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
def box17503_15_gram1333_left : Option (Grid 11) := box17503_15_gram1333_leftRows.map Grid.ofRows
theorem box17503_15_gram1333_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1333_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram1333_left := by decide +kernel

def box17503_15_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1333_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
def box17503_15_gram1333_right : Option (Grid 11) := box17503_15_gram1333_rightRows.map Grid.ofRows
theorem box17503_15_gram1333_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1333_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram1333_right := by decide +kernel

theorem box17503_15_gram1372_run : box17503_15_gram836_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram836_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram836_right

def box17503_15_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram836_right 0 0 1 8 (105619816064869) false).map Grid.toRows)
def box17503_15_gram1372_left : Option (Grid 11) := box17503_15_gram1372_leftRows.map Grid.ofRows
theorem box17503_15_gram1372_left_eq : splitChild? row17503Orientation.signs box17503_15_gram836_right 0 0 1 8 (105619816064869) false = box17503_15_gram1372_left := by decide +kernel

def box17503_15_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram836_right 0 0 1 8 (105619816064869) true).map Grid.toRows)
def box17503_15_gram1372_right : Option (Grid 11) := box17503_15_gram1372_rightRows.map Grid.ofRows
theorem box17503_15_gram1372_right_eq : splitChild? row17503Orientation.signs box17503_15_gram836_right 0 0 1 8 (105619816064869) true = box17503_15_gram1372_right := by decide +kernel

theorem box17503_15_gram1373_run : box17503_15_gram1372_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1372_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1372_left

def box17503_15_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1372_left 0 0 1 10 (151981013213558) false).map Grid.toRows)
def box17503_15_gram1373_left : Option (Grid 11) := box17503_15_gram1373_leftRows.map Grid.ofRows
theorem box17503_15_gram1373_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1372_left 0 0 1 10 (151981013213558) false = box17503_15_gram1373_left := by decide +kernel

def box17503_15_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1372_left 0 0 1 10 (151981013213558) true).map Grid.toRows)
def box17503_15_gram1373_right : Option (Grid 11) := box17503_15_gram1373_rightRows.map Grid.ofRows
theorem box17503_15_gram1373_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1372_left 0 0 1 10 (151981013213558) true = box17503_15_gram1373_right := by decide +kernel

def box17503_15_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1373_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_15_gram1401_run0 : Option (Grid 11) := box17503_15_gram1401_run0Rows.map Grid.ofRows
theorem box17503_15_gram1401_run0_eq : (box17503_15_gram1373_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1401_run0 := by decide +kernel

theorem box17503_15_gram1401_run : box17503_15_gram1373_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram1401_run0 :=
  box17503_15_gram1401_run0_eq

def box17503_15_gram1401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_run0 0 0 8 10 (-53751889668118) false).map Grid.toRows)
def box17503_15_gram1401_left : Option (Grid 11) := box17503_15_gram1401_leftRows.map Grid.ofRows
theorem box17503_15_gram1401_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_run0 0 0 8 10 (-53751889668118) false = box17503_15_gram1401_left := by decide +kernel

def box17503_15_gram1401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_run0 0 0 8 10 (-53751889668118) true).map Grid.toRows)
def box17503_15_gram1401_right : Option (Grid 11) := box17503_15_gram1401_rightRows.map Grid.ofRows
theorem box17503_15_gram1401_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_run0 0 0 8 10 (-53751889668118) true = box17503_15_gram1401_right := by decide +kernel

theorem box17503_15_gram1450_run : box17503_15_gram1372_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1372_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1372_right

def box17503_15_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1372_right 0 0 1 10 (151981013213558) false).map Grid.toRows)
def box17503_15_gram1450_left : Option (Grid 11) := box17503_15_gram1450_leftRows.map Grid.ofRows
theorem box17503_15_gram1450_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1372_right 0 0 1 10 (151981013213558) false = box17503_15_gram1450_left := by decide +kernel

def box17503_15_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1372_right 0 0 1 10 (151981013213558) true).map Grid.toRows)
def box17503_15_gram1450_right : Option (Grid 11) := box17503_15_gram1450_rightRows.map Grid.ofRows
theorem box17503_15_gram1450_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1372_right 0 0 1 10 (151981013213558) true = box17503_15_gram1450_right := by decide +kernel

theorem box17503_15_gram1451_run : box17503_15_gram1450_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1450_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1450_left

def box17503_15_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1450_left 0 0 8 10 (-53751889668118) false).map Grid.toRows)
def box17503_15_gram1451_left : Option (Grid 11) := box17503_15_gram1451_leftRows.map Grid.ofRows
theorem box17503_15_gram1451_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1450_left 0 0 8 10 (-53751889668118) false = box17503_15_gram1451_left := by decide +kernel

def box17503_15_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1450_left 0 0 8 10 (-53751889668118) true).map Grid.toRows)
def box17503_15_gram1451_right : Option (Grid 11) := box17503_15_gram1451_rightRows.map Grid.ofRows
theorem box17503_15_gram1451_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1450_left 0 0 8 10 (-53751889668118) true = box17503_15_gram1451_right := by decide +kernel

theorem box17503_15_gram1452_run : box17503_15_gram1451_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1451_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1451_left

def box17503_15_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1451_left 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram1452_left : Option (Grid 11) := box17503_15_gram1452_leftRows.map Grid.ofRows
theorem box17503_15_gram1452_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1451_left 0 0 1 8 (153357695525573) false = box17503_15_gram1452_left := by decide +kernel

def box17503_15_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1451_left 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram1452_right : Option (Grid 11) := box17503_15_gram1452_rightRows.map Grid.ofRows
theorem box17503_15_gram1452_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1451_left 0 0 1 8 (153357695525573) true = box17503_15_gram1452_right := by decide +kernel

theorem box17503_15_gram1453_run : box17503_15_gram1452_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1452_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1452_left

def box17503_15_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1452_left 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1453_left : Option (Grid 11) := box17503_15_gram1453_leftRows.map Grid.ofRows
theorem box17503_15_gram1453_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1452_left 0 0 1 10 (127423732327198) false = box17503_15_gram1453_left := by decide +kernel

def box17503_15_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1452_left 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1453_right : Option (Grid 11) := box17503_15_gram1453_rightRows.map Grid.ofRows
theorem box17503_15_gram1453_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1452_left 0 0 1 10 (127423732327198) true = box17503_15_gram1453_right := by decide +kernel

def box17503_15_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1453_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_15_gram1493_run0 : Option (Grid 11) := box17503_15_gram1493_run0Rows.map Grid.ofRows
theorem box17503_15_gram1493_run0_eq : (box17503_15_gram1453_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_15_gram1493_run0 := by decide +kernel

theorem box17503_15_gram1493_run : box17503_15_gram1453_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_15_gram1493_run0 :=
  box17503_15_gram1493_run0_eq

def box17503_15_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram1493_left : Option (Grid 11) := box17503_15_gram1493_leftRows.map Grid.ofRows
theorem box17503_15_gram1493_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram1493_left := by decide +kernel

def box17503_15_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1493_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram1493_right : Option (Grid 11) := box17503_15_gram1493_rightRows.map Grid.ofRows
theorem box17503_15_gram1493_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1493_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram1493_right := by decide +kernel

def box17503_15_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1452_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram1546_run0 : Option (Grid 11) := box17503_15_gram1546_run0Rows.map Grid.ofRows
theorem box17503_15_gram1546_run0_eq : (box17503_15_gram1452_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram1546_run0 := by decide +kernel

theorem box17503_15_gram1546_run : box17503_15_gram1452_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram1546_run0 :=
  box17503_15_gram1546_run0_eq

def box17503_15_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1546_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1546_left : Option (Grid 11) := box17503_15_gram1546_leftRows.map Grid.ofRows
theorem box17503_15_gram1546_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1546_run0 0 0 1 10 (127423732327198) false = box17503_15_gram1546_left := by decide +kernel

def box17503_15_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1546_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1546_right : Option (Grid 11) := box17503_15_gram1546_rightRows.map Grid.ofRows
theorem box17503_15_gram1546_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1546_run0 0 0 1 10 (127423732327198) true = box17503_15_gram1546_right := by decide +kernel

theorem box17503_15_gram1547_run : box17503_15_gram1546_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1546_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1546_left

def box17503_15_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1546_left 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram1547_left : Option (Grid 11) := box17503_15_gram1547_leftRows.map Grid.ofRows
theorem box17503_15_gram1547_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1546_left 0 0 8 10 (-78309170554478) false = box17503_15_gram1547_left := by decide +kernel

def box17503_15_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1546_left 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram1547_right : Option (Grid 11) := box17503_15_gram1547_rightRows.map Grid.ofRows
theorem box17503_15_gram1547_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1546_left 0 0 8 10 (-78309170554478) true = box17503_15_gram1547_right := by decide +kernel

theorem box17503_15_gram1548_run : box17503_15_gram1547_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1547_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1547_left

def box17503_15_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1547_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram1548_left : Option (Grid 11) := box17503_15_gram1548_leftRows.map Grid.ofRows
theorem box17503_15_gram1548_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1547_left 0 0 1 8 (177226635255925) false = box17503_15_gram1548_left := by decide +kernel

def box17503_15_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1547_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram1548_right : Option (Grid 11) := box17503_15_gram1548_rightRows.map Grid.ofRows
theorem box17503_15_gram1548_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1547_left 0 0 1 8 (177226635255925) true = box17503_15_gram1548_right := by decide +kernel

theorem box17503_15_gram1549_run : box17503_15_gram1548_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1548_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1548_left

def box17503_15_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1548_left 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram1549_left : Option (Grid 11) := box17503_15_gram1549_leftRows.map Grid.ofRows
theorem box17503_15_gram1549_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1548_left 0 0 1 10 (115145091884018) false = box17503_15_gram1549_left := by decide +kernel

def box17503_15_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1548_left 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram1549_right : Option (Grid 11) := box17503_15_gram1549_rightRows.map Grid.ofRows
theorem box17503_15_gram1549_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1548_left 0 0 1 10 (115145091884018) true = box17503_15_gram1549_right := by decide +kernel

def box17503_15_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1548_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_15_gram1588_run0 : Option (Grid 11) := box17503_15_gram1588_run0Rows.map Grid.ofRows
theorem box17503_15_gram1588_run0_eq : (box17503_15_gram1548_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_15_gram1588_run0 := by decide +kernel

theorem box17503_15_gram1588_run : box17503_15_gram1548_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_15_gram1588_run0 :=
  box17503_15_gram1588_run0_eq

def box17503_15_gram1588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1588_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram1588_left : Option (Grid 11) := box17503_15_gram1588_leftRows.map Grid.ofRows
theorem box17503_15_gram1588_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1588_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1588_left := by decide +kernel

def box17503_15_gram1588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1588_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram1588_right : Option (Grid 11) := box17503_15_gram1588_rightRows.map Grid.ofRows
theorem box17503_15_gram1588_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1588_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1588_right := by decide +kernel

theorem box17503_15_gram1589_run : box17503_15_gram1588_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1588_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1588_left

def box17503_15_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1588_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
def box17503_15_gram1589_left : Option (Grid 11) := box17503_15_gram1589_leftRows.map Grid.ofRows
theorem box17503_15_gram1589_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1588_left 0 0 8 10 (-90587810997658) false = box17503_15_gram1589_left := by decide +kernel

def box17503_15_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1588_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
def box17503_15_gram1589_right : Option (Grid 11) := box17503_15_gram1589_rightRows.map Grid.ofRows
theorem box17503_15_gram1589_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1588_left 0 0 8 10 (-90587810997658) true = box17503_15_gram1589_right := by decide +kernel

def box17503_15_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1588_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_15_gram1638_run0 : Option (Grid 11) := box17503_15_gram1638_run0Rows.map Grid.ofRows
theorem box17503_15_gram1638_run0_eq : (box17503_15_gram1588_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1638_run0 := by decide +kernel

theorem box17503_15_gram1638_run : box17503_15_gram1588_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1638_run0 :=
  box17503_15_gram1638_run0_eq

def box17503_15_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1638_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
def box17503_15_gram1638_left : Option (Grid 11) := box17503_15_gram1638_leftRows.map Grid.ofRows
theorem box17503_15_gram1638_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1638_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1638_left := by decide +kernel

def box17503_15_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1638_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
def box17503_15_gram1638_right : Option (Grid 11) := box17503_15_gram1638_rightRows.map Grid.ofRows
theorem box17503_15_gram1638_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1638_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1638_right := by decide +kernel

theorem box17503_15_gram1679_run : box17503_15_gram1547_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1547_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1547_right

def box17503_15_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1547_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram1679_left : Option (Grid 11) := box17503_15_gram1679_leftRows.map Grid.ofRows
theorem box17503_15_gram1679_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1547_right 0 0 1 8 (177226635255925) false = box17503_15_gram1679_left := by decide +kernel

def box17503_15_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1547_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram1679_right : Option (Grid 11) := box17503_15_gram1679_rightRows.map Grid.ofRows
theorem box17503_15_gram1679_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1547_right 0 0 1 8 (177226635255925) true = box17503_15_gram1679_right := by decide +kernel

def box17503_15_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1679_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram1705_run0 : Option (Grid 11) := box17503_15_gram1705_run0Rows.map Grid.ofRows
theorem box17503_15_gram1705_run0_eq : (box17503_15_gram1679_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram1705_run0 := by decide +kernel

theorem box17503_15_gram1705_run : box17503_15_gram1679_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram1705_run0 :=
  box17503_15_gram1705_run0_eq

def box17503_15_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1705_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram1705_left : Option (Grid 11) := box17503_15_gram1705_leftRows.map Grid.ofRows
theorem box17503_15_gram1705_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1705_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1705_left := by decide +kernel

def box17503_15_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1705_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram1705_right : Option (Grid 11) := box17503_15_gram1705_rightRows.map Grid.ofRows
theorem box17503_15_gram1705_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1705_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1705_right := by decide +kernel

def box17503_15_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1705_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_15_gram1739_run0 : Option (Grid 11) := box17503_15_gram1739_run0Rows.map Grid.ofRows
theorem box17503_15_gram1739_run0_eq : (box17503_15_gram1705_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram1739_run0 := by decide +kernel

theorem box17503_15_gram1739_run : box17503_15_gram1705_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_15_gram1739_run0 :=
  box17503_15_gram1739_run0_eq

def box17503_15_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1739_run0 0 0 8 10 (-66030530111298) false).map Grid.toRows)
def box17503_15_gram1739_left : Option (Grid 11) := box17503_15_gram1739_leftRows.map Grid.ofRows
theorem box17503_15_gram1739_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1739_run0 0 0 8 10 (-66030530111298) false = box17503_15_gram1739_left := by decide +kernel

def box17503_15_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1739_run0 0 0 8 10 (-66030530111298) true).map Grid.toRows)
def box17503_15_gram1739_right : Option (Grid 11) := box17503_15_gram1739_rightRows.map Grid.ofRows
theorem box17503_15_gram1739_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1739_run0 0 0 8 10 (-66030530111298) true = box17503_15_gram1739_right := by decide +kernel

def box17503_15_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1546_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_15_gram1784_run0 : Option (Grid 11) := box17503_15_gram1784_run0Rows.map Grid.ofRows
theorem box17503_15_gram1784_run0_eq : (box17503_15_gram1546_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram1784_run0 := by decide +kernel

theorem box17503_15_gram1784_run : box17503_15_gram1546_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram1784_run0 :=
  box17503_15_gram1784_run0_eq

def box17503_15_gram1784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram1784_left : Option (Grid 11) := box17503_15_gram1784_leftRows.map Grid.ofRows
theorem box17503_15_gram1784_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram1784_left := by decide +kernel

def box17503_15_gram1784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram1784_right : Option (Grid 11) := box17503_15_gram1784_rightRows.map Grid.ofRows
theorem box17503_15_gram1784_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram1784_right := by decide +kernel

theorem box17503_15_gram1785_run : box17503_15_gram1784_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1784_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1784_left

def box17503_15_gram1785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram1785_left : Option (Grid 11) := box17503_15_gram1785_leftRows.map Grid.ofRows
theorem box17503_15_gram1785_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_left 0 0 1 8 (177226635255925) false = box17503_15_gram1785_left := by decide +kernel

def box17503_15_gram1785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram1785_right : Option (Grid 11) := box17503_15_gram1785_rightRows.map Grid.ofRows
theorem box17503_15_gram1785_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_left 0 0 1 8 (177226635255925) true = box17503_15_gram1785_right := by decide +kernel

def box17503_15_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1785_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_15_gram1786_run0 : Option (Grid 11) := box17503_15_gram1786_run0Rows.map Grid.ofRows
theorem box17503_15_gram1786_run0_eq : (box17503_15_gram1785_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1786_run0 := by decide +kernel

theorem box17503_15_gram1786_run : box17503_15_gram1785_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1786_run0 :=
  box17503_15_gram1786_run0_eq

def box17503_15_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1786_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram1786_left : Option (Grid 11) := box17503_15_gram1786_leftRows.map Grid.ofRows
theorem box17503_15_gram1786_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1786_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1786_left := by decide +kernel

def box17503_15_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1786_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram1786_right : Option (Grid 11) := box17503_15_gram1786_rightRows.map Grid.ofRows
theorem box17503_15_gram1786_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1786_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1786_right := by decide +kernel

theorem box17503_15_gram1787_run : box17503_15_gram1786_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1786_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1786_left

def box17503_15_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1786_left 0 0 8 10 (-90587810997658) false).map Grid.toRows)
def box17503_15_gram1787_left : Option (Grid 11) := box17503_15_gram1787_leftRows.map Grid.ofRows
theorem box17503_15_gram1787_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1786_left 0 0 8 10 (-90587810997658) false = box17503_15_gram1787_left := by decide +kernel

def box17503_15_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1786_left 0 0 8 10 (-90587810997658) true).map Grid.toRows)
def box17503_15_gram1787_right : Option (Grid 11) := box17503_15_gram1787_rightRows.map Grid.ofRows
theorem box17503_15_gram1787_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1786_left 0 0 8 10 (-90587810997658) true = box17503_15_gram1787_right := by decide +kernel

def box17503_15_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1785_right.bind (run row17503Orientation.signs 8 0x93814381903191a8519887a1a08184318031))).map Grid.toRows)
def box17503_15_gram1839_run0 : Option (Grid 11) := box17503_15_gram1839_run0Rows.map Grid.ofRows
theorem box17503_15_gram1839_run0_eq : (box17503_15_gram1785_right.bind (run row17503Orientation.signs 8 0x93814381903191a8519887a1a08184318031)) = box17503_15_gram1839_run0 := by decide +kernel

def box17503_15_gram1839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1839_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
def box17503_15_gram1839_run8 : Option (Grid 11) := box17503_15_gram1839_run8Rows.map Grid.ofRows
theorem box17503_15_gram1839_run8_eq : (box17503_15_gram1839_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram1839_run8 := by decide +kernel

theorem box17503_15_gram1839_run : box17503_15_gram1785_right.bind (run row17503Orientation.signs 9 0x93814381903191a8519887a1a08184318031) = box17503_15_gram1839_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93814381903191a8519887a1a08184318031 box17503_15_gram1839_run0_eq (box17503_15_gram1839_run8_eq)

def box17503_15_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1839_run8 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram1839_left : Option (Grid 11) := box17503_15_gram1839_leftRows.map Grid.ofRows
theorem box17503_15_gram1839_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1839_run8 0 0 1 10 (139702372770378) false = box17503_15_gram1839_left := by decide +kernel

def box17503_15_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1839_run8 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram1839_right : Option (Grid 11) := box17503_15_gram1839_rightRows.map Grid.ofRows
theorem box17503_15_gram1839_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1839_run8 0 0 1 10 (139702372770378) true = box17503_15_gram1839_right := by decide +kernel

theorem box17503_15_gram1862_run : box17503_15_gram1784_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1784_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1784_right

def box17503_15_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram1862_left : Option (Grid 11) := box17503_15_gram1862_leftRows.map Grid.ofRows
theorem box17503_15_gram1862_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_right 0 0 1 8 (177226635255925) false = box17503_15_gram1862_left := by decide +kernel

def box17503_15_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1784_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram1862_right : Option (Grid 11) := box17503_15_gram1862_rightRows.map Grid.ofRows
theorem box17503_15_gram1862_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1784_right 0 0 1 8 (177226635255925) true = box17503_15_gram1862_right := by decide +kernel

theorem box17503_15_gram1863_run : box17503_15_gram1862_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1862_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1862_left

def box17503_15_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1862_left 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram1863_left : Option (Grid 11) := box17503_15_gram1863_leftRows.map Grid.ofRows
theorem box17503_15_gram1863_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1862_left 0 0 1 10 (139702372770378) false = box17503_15_gram1863_left := by decide +kernel

def box17503_15_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1862_left 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram1863_right : Option (Grid 11) := box17503_15_gram1863_rightRows.map Grid.ofRows
theorem box17503_15_gram1863_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1862_left 0 0 1 10 (139702372770378) true = box17503_15_gram1863_right := by decide +kernel

def box17503_15_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1862_right.bind (run row17503Orientation.signs 2 0x90418431))).map Grid.toRows)
def box17503_15_gram1902_run0 : Option (Grid 11) := box17503_15_gram1902_run0Rows.map Grid.ofRows
theorem box17503_15_gram1902_run0_eq : (box17503_15_gram1862_right.bind (run row17503Orientation.signs 2 0x90418431)) = box17503_15_gram1902_run0 := by decide +kernel

theorem box17503_15_gram1902_run : box17503_15_gram1862_right.bind (run row17503Orientation.signs 2 0x90418431) = box17503_15_gram1902_run0 :=
  box17503_15_gram1902_run0_eq

def box17503_15_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1902_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram1902_left : Option (Grid 11) := box17503_15_gram1902_leftRows.map Grid.ofRows
theorem box17503_15_gram1902_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1902_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1902_left := by decide +kernel

def box17503_15_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1902_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram1902_right : Option (Grid 11) := box17503_15_gram1902_rightRows.map Grid.ofRows
theorem box17503_15_gram1902_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1902_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1902_right := by decide +kernel

theorem box17503_15_gram1903_run : box17503_15_gram1902_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1902_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1902_left

def box17503_15_gram1903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1902_left 0 0 8 10 (-66030530111298) false).map Grid.toRows)
def box17503_15_gram1903_left : Option (Grid 11) := box17503_15_gram1903_leftRows.map Grid.ofRows
theorem box17503_15_gram1903_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1902_left 0 0 8 10 (-66030530111298) false = box17503_15_gram1903_left := by decide +kernel

def box17503_15_gram1903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1902_left 0 0 8 10 (-66030530111298) true).map Grid.toRows)
def box17503_15_gram1903_right : Option (Grid 11) := box17503_15_gram1903_rightRows.map Grid.ofRows
theorem box17503_15_gram1903_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1902_left 0 0 8 10 (-66030530111298) true = box17503_15_gram1903_right := by decide +kernel

theorem box17503_15_gram1963_run : box17503_15_gram1451_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1451_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1451_right

def box17503_15_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1451_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram1963_left : Option (Grid 11) := box17503_15_gram1963_leftRows.map Grid.ofRows
theorem box17503_15_gram1963_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1451_right 0 0 1 8 (153357695525573) false = box17503_15_gram1963_left := by decide +kernel

def box17503_15_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1451_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram1963_right : Option (Grid 11) := box17503_15_gram1963_rightRows.map Grid.ofRows
theorem box17503_15_gram1963_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1451_right 0 0 1 8 (153357695525573) true = box17503_15_gram1963_right := by decide +kernel

def box17503_15_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1963_left.bind (run row17503Orientation.signs 2 0xa0838031))).map Grid.toRows)
def box17503_15_gram1964_run0 : Option (Grid 11) := box17503_15_gram1964_run0Rows.map Grid.ofRows
theorem box17503_15_gram1964_run0_eq : (box17503_15_gram1963_left.bind (run row17503Orientation.signs 2 0xa0838031)) = box17503_15_gram1964_run0 := by decide +kernel

theorem box17503_15_gram1964_run : box17503_15_gram1963_left.bind (run row17503Orientation.signs 2 0xa0838031) = box17503_15_gram1964_run0 :=
  box17503_15_gram1964_run0_eq

def box17503_15_gram1964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1964_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram1964_left : Option (Grid 11) := box17503_15_gram1964_leftRows.map Grid.ofRows
theorem box17503_15_gram1964_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1964_run0 0 0 1 10 (127423732327198) false = box17503_15_gram1964_left := by decide +kernel

def box17503_15_gram1964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1964_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram1964_right : Option (Grid 11) := box17503_15_gram1964_rightRows.map Grid.ofRows
theorem box17503_15_gram1964_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1964_run0 0 0 1 10 (127423732327198) true = box17503_15_gram1964_right := by decide +kernel

def box17503_15_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1964_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
def box17503_15_gram1986_run0 : Option (Grid 11) := box17503_15_gram1986_run0Rows.map Grid.ofRows
theorem box17503_15_gram1986_run0_eq : (box17503_15_gram1964_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_15_gram1986_run0 := by decide +kernel

theorem box17503_15_gram1986_run : box17503_15_gram1964_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_15_gram1986_run0 :=
  box17503_15_gram1986_run0_eq

def box17503_15_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1986_run0 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram1986_left : Option (Grid 11) := box17503_15_gram1986_leftRows.map Grid.ofRows
theorem box17503_15_gram1986_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1986_run0 0 0 8 10 (-29194608781758) false = box17503_15_gram1986_left := by decide +kernel

def box17503_15_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1986_run0 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram1986_right : Option (Grid 11) := box17503_15_gram1986_rightRows.map Grid.ofRows
theorem box17503_15_gram1986_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1986_run0 0 0 8 10 (-29194608781758) true = box17503_15_gram1986_right := by decide +kernel

def box17503_15_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1963_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram2029_run0 : Option (Grid 11) := box17503_15_gram2029_run0Rows.map Grid.ofRows
theorem box17503_15_gram2029_run0_eq : (box17503_15_gram1963_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram2029_run0 := by decide +kernel

theorem box17503_15_gram2029_run : box17503_15_gram1963_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram2029_run0 :=
  box17503_15_gram2029_run0_eq

def box17503_15_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2029_run0 0 0 1 10 (127423732327198) false).map Grid.toRows)
def box17503_15_gram2029_left : Option (Grid 11) := box17503_15_gram2029_leftRows.map Grid.ofRows
theorem box17503_15_gram2029_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2029_run0 0 0 1 10 (127423732327198) false = box17503_15_gram2029_left := by decide +kernel

def box17503_15_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2029_run0 0 0 1 10 (127423732327198) true).map Grid.toRows)
def box17503_15_gram2029_right : Option (Grid 11) := box17503_15_gram2029_rightRows.map Grid.ofRows
theorem box17503_15_gram2029_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2029_run0 0 0 1 10 (127423732327198) true = box17503_15_gram2029_right := by decide +kernel

theorem box17503_15_gram2030_run : box17503_15_gram2029_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2029_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2029_left

def box17503_15_gram2030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2029_left 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram2030_left : Option (Grid 11) := box17503_15_gram2030_leftRows.map Grid.ofRows
theorem box17503_15_gram2030_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2029_left 0 0 8 10 (-29194608781758) false = box17503_15_gram2030_left := by decide +kernel

def box17503_15_gram2030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2029_left 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram2030_right : Option (Grid 11) := box17503_15_gram2030_rightRows.map Grid.ofRows
theorem box17503_15_gram2030_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2029_left 0 0 8 10 (-29194608781758) true = box17503_15_gram2030_right := by decide +kernel

theorem box17503_15_gram2031_run : box17503_15_gram2030_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2030_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2030_left

def box17503_15_gram2031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2030_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2031_left : Option (Grid 11) := box17503_15_gram2031_leftRows.map Grid.ofRows
theorem box17503_15_gram2031_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2030_left 0 0 1 8 (177226635255925) false = box17503_15_gram2031_left := by decide +kernel

def box17503_15_gram2031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2030_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2031_right : Option (Grid 11) := box17503_15_gram2031_rightRows.map Grid.ofRows
theorem box17503_15_gram2031_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2030_left 0 0 1 8 (177226635255925) true = box17503_15_gram2031_right := by decide +kernel

def box17503_15_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2031_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram2057_run0 : Option (Grid 11) := box17503_15_gram2057_run0Rows.map Grid.ofRows
theorem box17503_15_gram2057_run0_eq : (box17503_15_gram2031_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram2057_run0 := by decide +kernel

theorem box17503_15_gram2057_run : box17503_15_gram2031_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram2057_run0 :=
  box17503_15_gram2057_run0_eq

def box17503_15_gram2057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram2057_left : Option (Grid 11) := box17503_15_gram2057_leftRows.map Grid.ofRows
theorem box17503_15_gram2057_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_run0 0 0 1 10 (115145091884018) false = box17503_15_gram2057_left := by decide +kernel

def box17503_15_gram2057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram2057_right : Option (Grid 11) := box17503_15_gram2057_rightRows.map Grid.ofRows
theorem box17503_15_gram2057_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_run0 0 0 1 10 (115145091884018) true = box17503_15_gram2057_right := by decide +kernel

def box17503_15_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2030_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_15_gram2122_run0 : Option (Grid 11) := box17503_15_gram2122_run0Rows.map Grid.ofRows
theorem box17503_15_gram2122_run0_eq : (box17503_15_gram2030_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_15_gram2122_run0 := by decide +kernel

theorem box17503_15_gram2122_run : box17503_15_gram2030_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_15_gram2122_run0 :=
  box17503_15_gram2122_run0_eq

def box17503_15_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2122_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2122_left : Option (Grid 11) := box17503_15_gram2122_leftRows.map Grid.ofRows
theorem box17503_15_gram2122_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2122_run0 0 0 1 8 (177226635255925) false = box17503_15_gram2122_left := by decide +kernel

def box17503_15_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2122_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2122_right : Option (Grid 11) := box17503_15_gram2122_rightRows.map Grid.ofRows
theorem box17503_15_gram2122_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2122_run0 0 0 1 8 (177226635255925) true = box17503_15_gram2122_right := by decide +kernel

def box17503_15_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2122_right.bind (run row17503Orientation.signs 2 0x51a88431))).map Grid.toRows)
def box17503_15_gram2140_run0 : Option (Grid 11) := box17503_15_gram2140_run0Rows.map Grid.ofRows
theorem box17503_15_gram2140_run0_eq : (box17503_15_gram2122_right.bind (run row17503Orientation.signs 2 0x51a88431)) = box17503_15_gram2140_run0 := by decide +kernel

theorem box17503_15_gram2140_run : box17503_15_gram2122_right.bind (run row17503Orientation.signs 2 0x51a88431) = box17503_15_gram2140_run0 :=
  box17503_15_gram2140_run0_eq

def box17503_15_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2140_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
def box17503_15_gram2140_left : Option (Grid 11) := box17503_15_gram2140_leftRows.map Grid.ofRows
theorem box17503_15_gram2140_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2140_run0 0 0 1 10 (115145091884018) false = box17503_15_gram2140_left := by decide +kernel

def box17503_15_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2140_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
def box17503_15_gram2140_right : Option (Grid 11) := box17503_15_gram2140_rightRows.map Grid.ofRows
theorem box17503_15_gram2140_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2140_run0 0 0 1 10 (115145091884018) true = box17503_15_gram2140_right := by decide +kernel

def box17503_15_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2140_right.bind (run row17503Orientation.signs 3 0x87a575a151a4))).map Grid.toRows)
def box17503_15_gram2156_run0 : Option (Grid 11) := box17503_15_gram2156_run0Rows.map Grid.ofRows
theorem box17503_15_gram2156_run0_eq : (box17503_15_gram2140_right.bind (run row17503Orientation.signs 3 0x87a575a151a4)) = box17503_15_gram2156_run0 := by decide +kernel

theorem box17503_15_gram2156_run : box17503_15_gram2140_right.bind (run row17503Orientation.signs 3 0x87a575a151a4) = box17503_15_gram2156_run0 :=
  box17503_15_gram2156_run0_eq

def box17503_15_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2156_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
def box17503_15_gram2156_left : Option (Grid 11) := box17503_15_gram2156_leftRows.map Grid.ofRows
theorem box17503_15_gram2156_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2156_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2156_left := by decide +kernel

def box17503_15_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2156_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
def box17503_15_gram2156_right : Option (Grid 11) := box17503_15_gram2156_rightRows.map Grid.ofRows
theorem box17503_15_gram2156_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2156_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2156_right := by decide +kernel

def box17503_15_gram2179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2029_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_15_gram2179_run0 : Option (Grid 11) := box17503_15_gram2179_run0Rows.map Grid.ofRows
theorem box17503_15_gram2179_run0_eq : (box17503_15_gram2029_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_15_gram2179_run0 := by decide +kernel

theorem box17503_15_gram2179_run : box17503_15_gram2029_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_15_gram2179_run0 :=
  box17503_15_gram2179_run0_eq

def box17503_15_gram2179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_run0 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram2179_left : Option (Grid 11) := box17503_15_gram2179_leftRows.map Grid.ofRows
theorem box17503_15_gram2179_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_run0 0 0 8 10 (-29194608781758) false = box17503_15_gram2179_left := by decide +kernel

def box17503_15_gram2179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_run0 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram2179_right : Option (Grid 11) := box17503_15_gram2179_rightRows.map Grid.ofRows
theorem box17503_15_gram2179_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_run0 0 0 8 10 (-29194608781758) true = box17503_15_gram2179_right := by decide +kernel

theorem box17503_15_gram2180_run : box17503_15_gram2179_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2179_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2179_left

def box17503_15_gram2180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2180_left : Option (Grid 11) := box17503_15_gram2180_leftRows.map Grid.ofRows
theorem box17503_15_gram2180_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_left 0 0 1 8 (177226635255925) false = box17503_15_gram2180_left := by decide +kernel

def box17503_15_gram2180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2180_right : Option (Grid 11) := box17503_15_gram2180_rightRows.map Grid.ofRows
theorem box17503_15_gram2180_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_left 0 0 1 8 (177226635255925) true = box17503_15_gram2180_right := by decide +kernel

theorem box17503_15_gram2181_run : box17503_15_gram2180_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2180_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2180_left

def box17503_15_gram2181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2180_left 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram2181_left : Option (Grid 11) := box17503_15_gram2181_leftRows.map Grid.ofRows
theorem box17503_15_gram2181_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2180_left 0 0 1 10 (139702372770378) false = box17503_15_gram2181_left := by decide +kernel

def box17503_15_gram2181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2180_left 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram2181_right : Option (Grid 11) := box17503_15_gram2181_rightRows.map Grid.ofRows
theorem box17503_15_gram2181_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2180_left 0 0 1 10 (139702372770378) true = box17503_15_gram2181_right := by decide +kernel

def box17503_15_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2180_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram2220_run0 : Option (Grid 11) := box17503_15_gram2220_run0Rows.map Grid.ofRows
theorem box17503_15_gram2220_run0_eq : (box17503_15_gram2180_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram2220_run0 := by decide +kernel

theorem box17503_15_gram2220_run : box17503_15_gram2180_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram2220_run0 :=
  box17503_15_gram2220_run0_eq

def box17503_15_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2220_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram2220_left : Option (Grid 11) := box17503_15_gram2220_leftRows.map Grid.ofRows
theorem box17503_15_gram2220_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2220_run0 0 0 1 10 (139702372770378) false = box17503_15_gram2220_left := by decide +kernel

def box17503_15_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2220_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram2220_right : Option (Grid 11) := box17503_15_gram2220_rightRows.map Grid.ofRows
theorem box17503_15_gram2220_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2220_run0 0 0 1 10 (139702372770378) true = box17503_15_gram2220_right := by decide +kernel

theorem box17503_15_gram2275_run : box17503_15_gram2179_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2179_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2179_right

def box17503_15_gram2275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2275_left : Option (Grid 11) := box17503_15_gram2275_leftRows.map Grid.ofRows
theorem box17503_15_gram2275_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_right 0 0 1 8 (177226635255925) false = box17503_15_gram2275_left := by decide +kernel

def box17503_15_gram2275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2179_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2275_right : Option (Grid 11) := box17503_15_gram2275_rightRows.map Grid.ofRows
theorem box17503_15_gram2275_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2179_right 0 0 1 8 (177226635255925) true = box17503_15_gram2275_right := by decide +kernel

theorem box17503_15_gram2276_run : box17503_15_gram2275_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2275_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2275_left

def box17503_15_gram2276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2275_left 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram2276_left : Option (Grid 11) := box17503_15_gram2276_leftRows.map Grid.ofRows
theorem box17503_15_gram2276_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2275_left 0 0 1 10 (139702372770378) false = box17503_15_gram2276_left := by decide +kernel

def box17503_15_gram2276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2275_left 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram2276_right : Option (Grid 11) := box17503_15_gram2276_rightRows.map Grid.ofRows
theorem box17503_15_gram2276_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2275_left 0 0 1 10 (139702372770378) true = box17503_15_gram2276_right := by decide +kernel

def box17503_15_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2275_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_15_gram2321_run0 : Option (Grid 11) := box17503_15_gram2321_run0Rows.map Grid.ofRows
theorem box17503_15_gram2321_run0_eq : (box17503_15_gram2275_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_15_gram2321_run0 := by decide +kernel

theorem box17503_15_gram2321_run : box17503_15_gram2275_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_15_gram2321_run0 :=
  box17503_15_gram2321_run0_eq

def box17503_15_gram2321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2321_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
def box17503_15_gram2321_left : Option (Grid 11) := box17503_15_gram2321_leftRows.map Grid.ofRows
theorem box17503_15_gram2321_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2321_run0 0 0 1 10 (139702372770378) false = box17503_15_gram2321_left := by decide +kernel

def box17503_15_gram2321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2321_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
def box17503_15_gram2321_right : Option (Grid 11) := box17503_15_gram2321_rightRows.map Grid.ofRows
theorem box17503_15_gram2321_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2321_run0 0 0 1 10 (139702372770378) true = box17503_15_gram2321_right := by decide +kernel

def box17503_15_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1450_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_15_gram2366_run0 : Option (Grid 11) := box17503_15_gram2366_run0Rows.map Grid.ofRows
theorem box17503_15_gram2366_run0_eq : (box17503_15_gram1450_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram2366_run0 := by decide +kernel

theorem box17503_15_gram2366_run : box17503_15_gram1450_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram2366_run0 :=
  box17503_15_gram2366_run0_eq

def box17503_15_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_run0 0 0 8 10 (-53751889668118) false).map Grid.toRows)
def box17503_15_gram2366_left : Option (Grid 11) := box17503_15_gram2366_leftRows.map Grid.ofRows
theorem box17503_15_gram2366_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_run0 0 0 8 10 (-53751889668118) false = box17503_15_gram2366_left := by decide +kernel

def box17503_15_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_run0 0 0 8 10 (-53751889668118) true).map Grid.toRows)
def box17503_15_gram2366_right : Option (Grid 11) := box17503_15_gram2366_rightRows.map Grid.ofRows
theorem box17503_15_gram2366_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_run0 0 0 8 10 (-53751889668118) true = box17503_15_gram2366_right := by decide +kernel

theorem box17503_15_gram2367_run : box17503_15_gram2366_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2366_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2366_left

def box17503_15_gram2367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_left 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram2367_left : Option (Grid 11) := box17503_15_gram2367_leftRows.map Grid.ofRows
theorem box17503_15_gram2367_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_left 0 0 1 8 (153357695525573) false = box17503_15_gram2367_left := by decide +kernel

def box17503_15_gram2367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_left 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram2367_right : Option (Grid 11) := box17503_15_gram2367_rightRows.map Grid.ofRows
theorem box17503_15_gram2367_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_left 0 0 1 8 (153357695525573) true = box17503_15_gram2367_right := by decide +kernel

theorem box17503_15_gram2368_run : box17503_15_gram2367_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2367_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2367_left

def box17503_15_gram2368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2367_left 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram2368_left : Option (Grid 11) := box17503_15_gram2368_leftRows.map Grid.ofRows
theorem box17503_15_gram2368_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2367_left 0 0 1 10 (176538294099918) false = box17503_15_gram2368_left := by decide +kernel

def box17503_15_gram2368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2367_left 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram2368_right : Option (Grid 11) := box17503_15_gram2368_rightRows.map Grid.ofRows
theorem box17503_15_gram2368_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2367_left 0 0 1 10 (176538294099918) true = box17503_15_gram2368_right := by decide +kernel

def box17503_15_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2368_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
def box17503_15_gram2369_run0 : Option (Grid 11) := box17503_15_gram2369_run0Rows.map Grid.ofRows
theorem box17503_15_gram2369_run0_eq : (box17503_15_gram2368_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram2369_run0 := by decide +kernel

theorem box17503_15_gram2369_run : box17503_15_gram2368_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram2369_run0 :=
  box17503_15_gram2369_run0_eq

def box17503_15_gram2369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram2369_left : Option (Grid 11) := box17503_15_gram2369_leftRows.map Grid.ofRows
theorem box17503_15_gram2369_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram2369_left := by decide +kernel

def box17503_15_gram2369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram2369_right : Option (Grid 11) := box17503_15_gram2369_rightRows.map Grid.ofRows
theorem box17503_15_gram2369_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram2369_right := by decide +kernel

theorem box17503_15_gram2370_run : box17503_15_gram2369_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2369_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2369_left

def box17503_15_gram2370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_left 0 0 1 8 (129488755795221) false).map Grid.toRows)
def box17503_15_gram2370_left : Option (Grid 11) := box17503_15_gram2370_leftRows.map Grid.ofRows
theorem box17503_15_gram2370_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_left 0 0 1 8 (129488755795221) false = box17503_15_gram2370_left := by decide +kernel

def box17503_15_gram2370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2369_left 0 0 1 8 (129488755795221) true).map Grid.toRows)
def box17503_15_gram2370_right : Option (Grid 11) := box17503_15_gram2370_rightRows.map Grid.ofRows
theorem box17503_15_gram2370_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2369_left 0 0 1 8 (129488755795221) true = box17503_15_gram2370_right := by decide +kernel

def box17503_15_gram2438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2368_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_15_gram2438_run0 : Option (Grid 11) := box17503_15_gram2438_run0Rows.map Grid.ofRows
theorem box17503_15_gram2438_run0_eq : (box17503_15_gram2368_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_15_gram2438_run0 := by decide +kernel

theorem box17503_15_gram2438_run : box17503_15_gram2368_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_15_gram2438_run0 :=
  box17503_15_gram2438_run0_eq

def box17503_15_gram2438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2438_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram2438_left : Option (Grid 11) := box17503_15_gram2438_leftRows.map Grid.ofRows
theorem box17503_15_gram2438_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2438_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram2438_left := by decide +kernel

def box17503_15_gram2438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2438_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram2438_right : Option (Grid 11) := box17503_15_gram2438_rightRows.map Grid.ofRows
theorem box17503_15_gram2438_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2438_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram2438_right := by decide +kernel

theorem box17503_15_gram2469_run : box17503_15_gram2367_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2367_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2367_right

def box17503_15_gram2469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2367_right 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram2469_left : Option (Grid 11) := box17503_15_gram2469_leftRows.map Grid.ofRows
theorem box17503_15_gram2469_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2367_right 0 0 1 10 (176538294099918) false = box17503_15_gram2469_left := by decide +kernel

def box17503_15_gram2469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2367_right 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram2469_right : Option (Grid 11) := box17503_15_gram2469_rightRows.map Grid.ofRows
theorem box17503_15_gram2469_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2367_right 0 0 1 10 (176538294099918) true = box17503_15_gram2469_right := by decide +kernel

def box17503_15_gram2470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2469_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
def box17503_15_gram2470_run0 : Option (Grid 11) := box17503_15_gram2470_run0Rows.map Grid.ofRows
theorem box17503_15_gram2470_run0_eq : (box17503_15_gram2469_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram2470_run0 := by decide +kernel

theorem box17503_15_gram2470_run : box17503_15_gram2469_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram2470_run0 :=
  box17503_15_gram2470_run0_eq

def box17503_15_gram2470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2470_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
def box17503_15_gram2470_left : Option (Grid 11) := box17503_15_gram2470_leftRows.map Grid.ofRows
theorem box17503_15_gram2470_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2470_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram2470_left := by decide +kernel

def box17503_15_gram2470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2470_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
def box17503_15_gram2470_right : Option (Grid 11) := box17503_15_gram2470_rightRows.map Grid.ofRows
theorem box17503_15_gram2470_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2470_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram2470_right := by decide +kernel

theorem box17503_15_gram2482_run : box17503_15_gram2470_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2470_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2470_right

def box17503_15_gram2482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2470_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2482_left : Option (Grid 11) := box17503_15_gram2482_leftRows.map Grid.ofRows
theorem box17503_15_gram2482_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2470_right 0 0 1 8 (177226635255925) false = box17503_15_gram2482_left := by decide +kernel

def box17503_15_gram2482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2470_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2482_right : Option (Grid 11) := box17503_15_gram2482_rightRows.map Grid.ofRows
theorem box17503_15_gram2482_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2470_right 0 0 1 8 (177226635255925) true = box17503_15_gram2482_right := by decide +kernel

def box17503_15_gram2483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2482_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_15_gram2483_run0 : Option (Grid 11) := box17503_15_gram2483_run0Rows.map Grid.ofRows
theorem box17503_15_gram2483_run0_eq : (box17503_15_gram2482_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2483_run0 := by decide +kernel

theorem box17503_15_gram2483_run : box17503_15_gram2482_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2483_run0 :=
  box17503_15_gram2483_run0_eq

def box17503_15_gram2483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2483_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
def box17503_15_gram2483_left : Option (Grid 11) := box17503_15_gram2483_leftRows.map Grid.ofRows
theorem box17503_15_gram2483_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2483_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2483_left := by decide +kernel

def box17503_15_gram2483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2483_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
def box17503_15_gram2483_right : Option (Grid 11) := box17503_15_gram2483_rightRows.map Grid.ofRows
theorem box17503_15_gram2483_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2483_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2483_right := by decide +kernel

theorem box17503_15_gram2528_run : box17503_15_gram2366_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2366_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2366_right

def box17503_15_gram2528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_right 0 0 1 8 (153357695525573) false).map Grid.toRows)
def box17503_15_gram2528_left : Option (Grid 11) := box17503_15_gram2528_leftRows.map Grid.ofRows
theorem box17503_15_gram2528_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_right 0 0 1 8 (153357695525573) false = box17503_15_gram2528_left := by decide +kernel

def box17503_15_gram2528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2366_right 0 0 1 8 (153357695525573) true).map Grid.toRows)
def box17503_15_gram2528_right : Option (Grid 11) := box17503_15_gram2528_rightRows.map Grid.ofRows
theorem box17503_15_gram2528_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2366_right 0 0 1 8 (153357695525573) true = box17503_15_gram2528_right := by decide +kernel

theorem box17503_15_gram2529_run : box17503_15_gram2528_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2528_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2528_left

def box17503_15_gram2529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2528_left 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram2529_left : Option (Grid 11) := box17503_15_gram2529_leftRows.map Grid.ofRows
theorem box17503_15_gram2529_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2528_left 0 0 1 10 (176538294099918) false = box17503_15_gram2529_left := by decide +kernel

def box17503_15_gram2529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2528_left 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram2529_right : Option (Grid 11) := box17503_15_gram2529_rightRows.map Grid.ofRows
theorem box17503_15_gram2529_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2528_left 0 0 1 10 (176538294099918) true = box17503_15_gram2529_right := by decide +kernel

theorem box17503_15_gram2530_run : box17503_15_gram2529_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2529_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2529_left

def box17503_15_gram2530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2529_left 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram2530_left : Option (Grid 11) := box17503_15_gram2530_leftRows.map Grid.ofRows
theorem box17503_15_gram2530_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2529_left 0 0 8 10 (-29194608781758) false = box17503_15_gram2530_left := by decide +kernel

def box17503_15_gram2530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2529_left 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram2530_right : Option (Grid 11) := box17503_15_gram2530_rightRows.map Grid.ofRows
theorem box17503_15_gram2530_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2529_left 0 0 8 10 (-29194608781758) true = box17503_15_gram2530_right := by decide +kernel

def box17503_15_gram2583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2529_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_15_gram2583_run0 : Option (Grid 11) := box17503_15_gram2583_run0Rows.map Grid.ofRows
theorem box17503_15_gram2583_run0_eq : (box17503_15_gram2529_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram2583_run0 := by decide +kernel

theorem box17503_15_gram2583_run : box17503_15_gram2529_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram2583_run0 :=
  box17503_15_gram2583_run0_eq

def box17503_15_gram2583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_run0 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram2583_left : Option (Grid 11) := box17503_15_gram2583_leftRows.map Grid.ofRows
theorem box17503_15_gram2583_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_run0 0 0 8 10 (-29194608781758) false = box17503_15_gram2583_left := by decide +kernel

def box17503_15_gram2583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2583_run0 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram2583_right : Option (Grid 11) := box17503_15_gram2583_rightRows.map Grid.ofRows
theorem box17503_15_gram2583_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2583_run0 0 0 8 10 (-29194608781758) true = box17503_15_gram2583_right := by decide +kernel

theorem box17503_15_gram2634_run : box17503_15_gram2528_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2528_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2528_right

def box17503_15_gram2634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2528_right 0 0 1 10 (176538294099918) false).map Grid.toRows)
def box17503_15_gram2634_left : Option (Grid 11) := box17503_15_gram2634_leftRows.map Grid.ofRows
theorem box17503_15_gram2634_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2528_right 0 0 1 10 (176538294099918) false = box17503_15_gram2634_left := by decide +kernel

def box17503_15_gram2634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2528_right 0 0 1 10 (176538294099918) true).map Grid.toRows)
def box17503_15_gram2634_right : Option (Grid 11) := box17503_15_gram2634_rightRows.map Grid.ofRows
theorem box17503_15_gram2634_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2528_right 0 0 1 10 (176538294099918) true = box17503_15_gram2634_right := by decide +kernel

theorem box17503_15_gram2635_run : box17503_15_gram2634_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2634_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2634_left

def box17503_15_gram2635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2634_left 0 0 8 10 (-29194608781758) false).map Grid.toRows)
def box17503_15_gram2635_left : Option (Grid 11) := box17503_15_gram2635_leftRows.map Grid.ofRows
theorem box17503_15_gram2635_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2634_left 0 0 8 10 (-29194608781758) false = box17503_15_gram2635_left := by decide +kernel

def box17503_15_gram2635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2634_left 0 0 8 10 (-29194608781758) true).map Grid.toRows)
def box17503_15_gram2635_right : Option (Grid 11) := box17503_15_gram2635_rightRows.map Grid.ofRows
theorem box17503_15_gram2635_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2634_left 0 0 8 10 (-29194608781758) true = box17503_15_gram2635_right := by decide +kernel

theorem box17503_15_gram2636_run : box17503_15_gram2635_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2635_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2635_left

def box17503_15_gram2636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2635_left 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2636_left : Option (Grid 11) := box17503_15_gram2636_leftRows.map Grid.ofRows
theorem box17503_15_gram2636_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2635_left 0 0 1 8 (177226635255925) false = box17503_15_gram2636_left := by decide +kernel

def box17503_15_gram2636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2635_left 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2636_right : Option (Grid 11) := box17503_15_gram2636_rightRows.map Grid.ofRows
theorem box17503_15_gram2636_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2635_left 0 0 1 8 (177226635255925) true = box17503_15_gram2636_right := by decide +kernel

def box17503_15_gram2637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2636_left.bind (run row17503Orientation.signs 2 0x51a451a8))).map Grid.toRows)
def box17503_15_gram2637_run0 : Option (Grid 11) := box17503_15_gram2637_run0Rows.map Grid.ofRows
theorem box17503_15_gram2637_run0_eq : (box17503_15_gram2636_left.bind (run row17503Orientation.signs 2 0x51a451a8)) = box17503_15_gram2637_run0 := by decide +kernel

theorem box17503_15_gram2637_run : box17503_15_gram2636_left.bind (run row17503Orientation.signs 2 0x51a451a8) = box17503_15_gram2637_run0 :=
  box17503_15_gram2637_run0_eq

def box17503_15_gram2637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2637_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
def box17503_15_gram2637_left : Option (Grid 11) := box17503_15_gram2637_leftRows.map Grid.ofRows
theorem box17503_15_gram2637_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2637_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2637_left := by decide +kernel

def box17503_15_gram2637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2637_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
def box17503_15_gram2637_right : Option (Grid 11) := box17503_15_gram2637_rightRows.map Grid.ofRows
theorem box17503_15_gram2637_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2637_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2637_right := by decide +kernel

def box17503_15_gram2677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2635_right.bind (run row17503Orientation.signs 5 0x84a554a151a4518353a8))).map Grid.toRows)
def box17503_15_gram2677_run0 : Option (Grid 11) := box17503_15_gram2677_run0Rows.map Grid.ofRows
theorem box17503_15_gram2677_run0_eq : (box17503_15_gram2635_right.bind (run row17503Orientation.signs 5 0x84a554a151a4518353a8)) = box17503_15_gram2677_run0 := by decide +kernel

theorem box17503_15_gram2677_run : box17503_15_gram2635_right.bind (run row17503Orientation.signs 5 0x84a554a151a4518353a8) = box17503_15_gram2677_run0 :=
  box17503_15_gram2677_run0_eq

def box17503_15_gram2677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2677_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
def box17503_15_gram2677_left : Option (Grid 11) := box17503_15_gram2677_leftRows.map Grid.ofRows
theorem box17503_15_gram2677_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2677_run0 0 0 1 8 (177226635255925) false = box17503_15_gram2677_left := by decide +kernel

def box17503_15_gram2677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2677_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
def box17503_15_gram2677_right : Option (Grid 11) := box17503_15_gram2677_rightRows.map Grid.ofRows
theorem box17503_15_gram2677_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2677_run0 0 0 1 8 (177226635255925) true = box17503_15_gram2677_right := by decide +kernel

theorem box17503_15_gram2678_run : box17503_15_gram2677_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2677_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2677_left

def box17503_15_gram2678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2677_left 0 0 1 10 (164259653656738) false).map Grid.toRows)
def box17503_15_gram2678_left : Option (Grid 11) := box17503_15_gram2678_leftRows.map Grid.ofRows
theorem box17503_15_gram2678_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2677_left 0 0 1 10 (164259653656738) false = box17503_15_gram2678_left := by decide +kernel

def box17503_15_gram2678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2677_left 0 0 1 10 (164259653656738) true).map Grid.toRows)
def box17503_15_gram2678_right : Option (Grid 11) := box17503_15_gram2678_rightRows.map Grid.ofRows
theorem box17503_15_gram2678_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2677_left 0 0 1 10 (164259653656738) true = box17503_15_gram2678_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
