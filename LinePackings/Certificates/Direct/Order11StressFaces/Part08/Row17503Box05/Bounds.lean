module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
def box17503_5_start : Option (Grid 11) := box17503_5_startRows.map Grid.ofRows
theorem box17503_5_start_eq : (some (angleStart row17503Pattern row17503Cuts (196367059260328, 196796924326324))) = box17503_5_start := by decide +kernel

def box17503_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210))).map Grid.toRows)
def box17503_5_gram0_run0 : Option (Grid 11) := box17503_5_gram0_run0Rows.map Grid.ofRows
theorem box17503_5_gram0_run0_eq : (box17503_5_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210)) = box17503_5_gram0_run0 := by decide +kernel

def box17503_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130))).map Grid.toRows)
def box17503_5_gram0_run8 : Option (Grid 11) := box17503_5_gram0_run8Rows.map Grid.ofRows
theorem box17503_5_gram0_run8_eq : (box17503_5_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130)) = box17503_5_gram0_run8 := by decide +kernel

theorem box17503_5_gram0_run : box17503_5_start.bind (run row17503Orientation.signs 12 0x612021303210213032102130321021303210403121303210) = box17503_5_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x612021303210213032102130321021303210403121303210 box17503_5_gram0_run0_eq (box17503_5_gram0_run8_eq)

def box17503_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram0_run8 0 0 1 10 (94653691289030) false).map Grid.toRows)
def box17503_5_gram0_left : Option (Grid 11) := box17503_5_gram0_leftRows.map Grid.ofRows
theorem box17503_5_gram0_left_eq : splitChild? row17503Orientation.signs box17503_5_gram0_run8 0 0 1 10 (94653691289030) false = box17503_5_gram0_left := by decide +kernel

def box17503_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram0_run8 0 0 1 10 (94653691289030) true).map Grid.toRows)
def box17503_5_gram0_right : Option (Grid 11) := box17503_5_gram0_rightRows.map Grid.ofRows
theorem box17503_5_gram0_right_eq : splitChild? row17503Orientation.signs box17503_5_gram0_run8 0 0 1 10 (94653691289030) true = box17503_5_gram0_right := by decide +kernel

theorem box17503_5_gram1_run : box17503_5_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram0_left

def box17503_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram0_left 0 0 8 10 (-94653691289030) false).map Grid.toRows)
def box17503_5_gram1_left : Option (Grid 11) := box17503_5_gram1_leftRows.map Grid.ofRows
theorem box17503_5_gram1_left_eq : splitChild? row17503Orientation.signs box17503_5_gram0_left 0 0 8 10 (-94653691289030) false = box17503_5_gram1_left := by decide +kernel

def box17503_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram0_left 0 0 8 10 (-94653691289030) true).map Grid.toRows)
def box17503_5_gram1_right : Option (Grid 11) := box17503_5_gram1_rightRows.map Grid.ofRows
theorem box17503_5_gram1_right_eq : splitChild? row17503Orientation.signs box17503_5_gram0_left 0 0 8 10 (-94653691289030) true = box17503_5_gram1_right := by decide +kernel

def box17503_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_5_gram2_run0 : Option (Grid 11) := box17503_5_gram2_run0Rows.map Grid.ofRows
theorem box17503_5_gram2_run0_eq : (box17503_5_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram2_run0 := by decide +kernel

theorem box17503_5_gram2_run : box17503_5_gram1_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram2_run0 :=
  box17503_5_gram2_run0_eq

def box17503_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram2_run0 0 0 1 8 (97887140219935) false).map Grid.toRows)
def box17503_5_gram2_left : Option (Grid 11) := box17503_5_gram2_leftRows.map Grid.ofRows
theorem box17503_5_gram2_left_eq : splitChild? row17503Orientation.signs box17503_5_gram2_run0 0 0 1 8 (97887140219935) false = box17503_5_gram2_left := by decide +kernel

def box17503_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram2_run0 0 0 1 8 (97887140219935) true).map Grid.toRows)
def box17503_5_gram2_right : Option (Grid 11) := box17503_5_gram2_rightRows.map Grid.ofRows
theorem box17503_5_gram2_right_eq : splitChild? row17503Orientation.signs box17503_5_gram2_run0 0 0 1 8 (97887140219935) true = box17503_5_gram2_right := by decide +kernel

theorem box17503_5_gram24_run : box17503_5_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram2_right

def box17503_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram2_right 0 0 1 10 (43582074770383) false).map Grid.toRows)
def box17503_5_gram24_left : Option (Grid 11) := box17503_5_gram24_leftRows.map Grid.ofRows
theorem box17503_5_gram24_left_eq : splitChild? row17503Orientation.signs box17503_5_gram2_right 0 0 1 10 (43582074770383) false = box17503_5_gram24_left := by decide +kernel

def box17503_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram2_right 0 0 1 10 (43582074770383) true).map Grid.toRows)
def box17503_5_gram24_right : Option (Grid 11) := box17503_5_gram24_rightRows.map Grid.ofRows
theorem box17503_5_gram24_right_eq : splitChild? row17503Orientation.signs box17503_5_gram2_right 0 0 1 10 (43582074770383) true = box17503_5_gram24_right := by decide +kernel

theorem box17503_5_gram25_run : box17503_5_gram24_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram24_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram24_left

def box17503_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram24_left 0 0 8 10 (-145725307807677) false).map Grid.toRows)
def box17503_5_gram25_left : Option (Grid 11) := box17503_5_gram25_leftRows.map Grid.ofRows
theorem box17503_5_gram25_left_eq : splitChild? row17503Orientation.signs box17503_5_gram24_left 0 0 8 10 (-145725307807677) false = box17503_5_gram25_left := by decide +kernel

def box17503_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram24_left 0 0 8 10 (-145725307807677) true).map Grid.toRows)
def box17503_5_gram25_right : Option (Grid 11) := box17503_5_gram25_rightRows.map Grid.ofRows
theorem box17503_5_gram25_right_eq : splitChild? row17503Orientation.signs box17503_5_gram24_left 0 0 8 10 (-145725307807677) true = box17503_5_gram25_right := by decide +kernel

theorem box17503_5_gram84_run : box17503_5_gram24_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram24_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram24_right

def box17503_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram24_right 0 0 8 10 (-145725307807677) false).map Grid.toRows)
def box17503_5_gram84_left : Option (Grid 11) := box17503_5_gram84_leftRows.map Grid.ofRows
theorem box17503_5_gram84_left_eq : splitChild? row17503Orientation.signs box17503_5_gram24_right 0 0 8 10 (-145725307807677) false = box17503_5_gram84_left := by decide +kernel

def box17503_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram24_right 0 0 8 10 (-145725307807677) true).map Grid.toRows)
def box17503_5_gram84_right : Option (Grid 11) := box17503_5_gram84_rightRows.map Grid.ofRows
theorem box17503_5_gram84_right_eq : splitChild? row17503Orientation.signs box17503_5_gram24_right 0 0 8 10 (-145725307807677) true = box17503_5_gram84_right := by decide +kernel

def box17503_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram84_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5))).map Grid.toRows)
def box17503_5_gram85_run0 : Option (Grid 11) := box17503_5_gram85_run0Rows.map Grid.ofRows
theorem box17503_5_gram85_run0_eq : (box17503_5_gram84_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5)) = box17503_5_gram85_run0 := by decide +kernel

theorem box17503_5_gram85_run : box17503_5_gram84_left.bind (run row17503Orientation.signs 6 0xa28582a5a28582a5a28582a5) = box17503_5_gram85_run0 :=
  box17503_5_gram85_run0_eq

def box17503_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram85_run0 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram85_left : Option (Grid 11) := box17503_5_gram85_leftRows.map Grid.ofRows
theorem box17503_5_gram85_left_eq : splitChild? row17503Orientation.signs box17503_5_gram85_run0 0 0 1 8 (147342032273129) false = box17503_5_gram85_left := by decide +kernel

def box17503_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram85_run0 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram85_right : Option (Grid 11) := box17503_5_gram85_rightRows.map Grid.ofRows
theorem box17503_5_gram85_right_eq : splitChild? row17503Orientation.signs box17503_5_gram85_run0 0 0 1 8 (147342032273129) true = box17503_5_gram85_right := by decide +kernel

theorem box17503_5_gram166_run : box17503_5_gram84_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram84_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram84_right

def box17503_5_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram84_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram166_left : Option (Grid 11) := box17503_5_gram166_leftRows.map Grid.ofRows
theorem box17503_5_gram166_left_eq : splitChild? row17503Orientation.signs box17503_5_gram84_right 0 0 1 8 (147342032273129) false = box17503_5_gram166_left := by decide +kernel

def box17503_5_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram84_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram166_right : Option (Grid 11) := box17503_5_gram166_rightRows.map Grid.ofRows
theorem box17503_5_gram166_right_eq : splitChild? row17503Orientation.signs box17503_5_gram84_right 0 0 1 8 (147342032273129) true = box17503_5_gram166_right := by decide +kernel

def box17503_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram166_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_5_gram186_run0 : Option (Grid 11) := box17503_5_gram186_run0Rows.map Grid.ofRows
theorem box17503_5_gram186_run0_eq : (box17503_5_gram166_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram186_run0 := by decide +kernel

theorem box17503_5_gram186_run : box17503_5_gram166_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram186_run0 :=
  box17503_5_gram186_run0_eq

def box17503_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram186_run0 0 0 1 10 (69117883029706) false).map Grid.toRows)
def box17503_5_gram186_left : Option (Grid 11) := box17503_5_gram186_leftRows.map Grid.ofRows
theorem box17503_5_gram186_left_eq : splitChild? row17503Orientation.signs box17503_5_gram186_run0 0 0 1 10 (69117883029706) false = box17503_5_gram186_left := by decide +kernel

def box17503_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram186_run0 0 0 1 10 (69117883029706) true).map Grid.toRows)
def box17503_5_gram186_right : Option (Grid 11) := box17503_5_gram186_rightRows.map Grid.ofRows
theorem box17503_5_gram186_right_eq : splitChild? row17503Orientation.signs box17503_5_gram186_run0 0 0 1 10 (69117883029706) true = box17503_5_gram186_right := by decide +kernel

def box17503_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram186_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_5_gram220_run0 : Option (Grid 11) := box17503_5_gram220_run0Rows.map Grid.ofRows
theorem box17503_5_gram220_run0_eq : (box17503_5_gram186_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_5_gram220_run0 := by decide +kernel

theorem box17503_5_gram220_run : box17503_5_gram186_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_5_gram220_run0 :=
  box17503_5_gram220_run0_eq

def box17503_5_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram220_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
def box17503_5_gram220_left : Option (Grid 11) := box17503_5_gram220_leftRows.map Grid.ofRows
theorem box17503_5_gram220_left_eq : splitChild? row17503Orientation.signs box17503_5_gram220_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram220_left := by decide +kernel

def box17503_5_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram220_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
def box17503_5_gram220_right : Option (Grid 11) := box17503_5_gram220_rightRows.map Grid.ofRows
theorem box17503_5_gram220_right_eq : splitChild? row17503Orientation.signs box17503_5_gram220_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram220_right := by decide +kernel

def box17503_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_5_gram336_run0 : Option (Grid 11) := box17503_5_gram336_run0Rows.map Grid.ofRows
theorem box17503_5_gram336_run0_eq : (box17503_5_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_5_gram336_run0 := by decide +kernel

theorem box17503_5_gram336_run : box17503_5_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_5_gram336_run0 :=
  box17503_5_gram336_run0_eq

def box17503_5_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram336_run0 0 0 8 10 (-94653691289030) false).map Grid.toRows)
def box17503_5_gram336_left : Option (Grid 11) := box17503_5_gram336_leftRows.map Grid.ofRows
theorem box17503_5_gram336_left_eq : splitChild? row17503Orientation.signs box17503_5_gram336_run0 0 0 8 10 (-94653691289030) false = box17503_5_gram336_left := by decide +kernel

def box17503_5_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram336_run0 0 0 8 10 (-94653691289030) true).map Grid.toRows)
def box17503_5_gram336_right : Option (Grid 11) := box17503_5_gram336_rightRows.map Grid.ofRows
theorem box17503_5_gram336_right_eq : splitChild? row17503Orientation.signs box17503_5_gram336_run0 0 0 8 10 (-94653691289030) true = box17503_5_gram336_right := by decide +kernel

def box17503_5_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram336_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_5_gram337_run0 : Option (Grid 11) := box17503_5_gram337_run0Rows.map Grid.ofRows
theorem box17503_5_gram337_run0_eq : (box17503_5_gram336_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_5_gram337_run0 := by decide +kernel

theorem box17503_5_gram337_run : box17503_5_gram336_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_5_gram337_run0 :=
  box17503_5_gram337_run0_eq

def box17503_5_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram337_run0 0 0 1 8 (97887140219935) false).map Grid.toRows)
def box17503_5_gram337_left : Option (Grid 11) := box17503_5_gram337_leftRows.map Grid.ofRows
theorem box17503_5_gram337_left_eq : splitChild? row17503Orientation.signs box17503_5_gram337_run0 0 0 1 8 (97887140219935) false = box17503_5_gram337_left := by decide +kernel

def box17503_5_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram337_run0 0 0 1 8 (97887140219935) true).map Grid.toRows)
def box17503_5_gram337_right : Option (Grid 11) := box17503_5_gram337_rightRows.map Grid.ofRows
theorem box17503_5_gram337_right_eq : splitChild? row17503Orientation.signs box17503_5_gram337_run0 0 0 1 8 (97887140219935) true = box17503_5_gram337_right := by decide +kernel

def box17503_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram337_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_5_gram338_run0 : Option (Grid 11) := box17503_5_gram338_run0Rows.map Grid.ofRows
theorem box17503_5_gram338_run0_eq : (box17503_5_gram337_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_5_gram338_run0 := by decide +kernel

theorem box17503_5_gram338_run : box17503_5_gram337_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_5_gram338_run0 :=
  box17503_5_gram338_run0_eq

def box17503_5_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram338_run0 0 0 1 10 (145725307807677) false).map Grid.toRows)
def box17503_5_gram338_left : Option (Grid 11) := box17503_5_gram338_leftRows.map Grid.ofRows
theorem box17503_5_gram338_left_eq : splitChild? row17503Orientation.signs box17503_5_gram338_run0 0 0 1 10 (145725307807677) false = box17503_5_gram338_left := by decide +kernel

def box17503_5_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram338_run0 0 0 1 10 (145725307807677) true).map Grid.toRows)
def box17503_5_gram338_right : Option (Grid 11) := box17503_5_gram338_rightRows.map Grid.ofRows
theorem box17503_5_gram338_right_eq : splitChild? row17503Orientation.signs box17503_5_gram338_run0 0 0 1 10 (145725307807677) true = box17503_5_gram338_right := by decide +kernel

def box17503_5_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram338_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_5_gram386_run0 : Option (Grid 11) := box17503_5_gram386_run0Rows.map Grid.ofRows
theorem box17503_5_gram386_run0_eq : (box17503_5_gram338_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram386_run0 := by decide +kernel

theorem box17503_5_gram386_run : box17503_5_gram338_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram386_run0 :=
  box17503_5_gram386_run0_eq

def box17503_5_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram386_run0 0 0 8 10 (-145725307807677) false).map Grid.toRows)
def box17503_5_gram386_left : Option (Grid 11) := box17503_5_gram386_leftRows.map Grid.ofRows
theorem box17503_5_gram386_left_eq : splitChild? row17503Orientation.signs box17503_5_gram386_run0 0 0 8 10 (-145725307807677) false = box17503_5_gram386_left := by decide +kernel

def box17503_5_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram386_run0 0 0 8 10 (-145725307807677) true).map Grid.toRows)
def box17503_5_gram386_right : Option (Grid 11) := box17503_5_gram386_rightRows.map Grid.ofRows
theorem box17503_5_gram386_right_eq : splitChild? row17503Orientation.signs box17503_5_gram386_run0 0 0 8 10 (-145725307807677) true = box17503_5_gram386_right := by decide +kernel

theorem box17503_5_gram410_run : box17503_5_gram386_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram386_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram386_right

def box17503_5_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram386_right 0 0 1 8 (48432248166740) false).map Grid.toRows)
def box17503_5_gram410_left : Option (Grid 11) := box17503_5_gram410_leftRows.map Grid.ofRows
theorem box17503_5_gram410_left_eq : splitChild? row17503Orientation.signs box17503_5_gram386_right 0 0 1 8 (48432248166740) false = box17503_5_gram410_left := by decide +kernel

def box17503_5_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram386_right 0 0 1 8 (48432248166740) true).map Grid.toRows)
def box17503_5_gram410_right : Option (Grid 11) := box17503_5_gram410_rightRows.map Grid.ofRows
theorem box17503_5_gram410_right_eq : splitChild? row17503Orientation.signs box17503_5_gram386_right 0 0 1 8 (48432248166740) true = box17503_5_gram410_right := by decide +kernel

theorem box17503_5_gram451_run : box17503_5_gram337_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram337_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram337_right

def box17503_5_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram337_right 0 0 1 10 (145725307807677) false).map Grid.toRows)
def box17503_5_gram451_left : Option (Grid 11) := box17503_5_gram451_leftRows.map Grid.ofRows
theorem box17503_5_gram451_left_eq : splitChild? row17503Orientation.signs box17503_5_gram337_right 0 0 1 10 (145725307807677) false = box17503_5_gram451_left := by decide +kernel

def box17503_5_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram337_right 0 0 1 10 (145725307807677) true).map Grid.toRows)
def box17503_5_gram451_right : Option (Grid 11) := box17503_5_gram451_rightRows.map Grid.ofRows
theorem box17503_5_gram451_right_eq : splitChild? row17503Orientation.signs box17503_5_gram337_right 0 0 1 10 (145725307807677) true = box17503_5_gram451_right := by decide +kernel

theorem box17503_5_gram452_run : box17503_5_gram451_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram451_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram451_left

def box17503_5_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram451_left 0 0 8 10 (-145725307807677) false).map Grid.toRows)
def box17503_5_gram452_left : Option (Grid 11) := box17503_5_gram452_leftRows.map Grid.ofRows
theorem box17503_5_gram452_left_eq : splitChild? row17503Orientation.signs box17503_5_gram451_left 0 0 8 10 (-145725307807677) false = box17503_5_gram452_left := by decide +kernel

def box17503_5_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram451_left 0 0 8 10 (-145725307807677) true).map Grid.toRows)
def box17503_5_gram452_right : Option (Grid 11) := box17503_5_gram452_rightRows.map Grid.ofRows
theorem box17503_5_gram452_right_eq : splitChild? row17503Orientation.signs box17503_5_gram451_left 0 0 8 10 (-145725307807677) true = box17503_5_gram452_right := by decide +kernel

theorem box17503_5_gram496_run : box17503_5_gram452_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram452_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram452_right

def box17503_5_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram452_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram496_left : Option (Grid 11) := box17503_5_gram496_leftRows.map Grid.ofRows
theorem box17503_5_gram496_left_eq : splitChild? row17503Orientation.signs box17503_5_gram452_right 0 0 1 8 (147342032273129) false = box17503_5_gram496_left := by decide +kernel

def box17503_5_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram452_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram496_right : Option (Grid 11) := box17503_5_gram496_rightRows.map Grid.ofRows
theorem box17503_5_gram496_right_eq : splitChild? row17503Orientation.signs box17503_5_gram452_right 0 0 1 8 (147342032273129) true = box17503_5_gram496_right := by decide +kernel

theorem box17503_5_gram497_run : box17503_5_gram496_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram496_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram496_left

def box17503_5_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram496_left 0 0 1 10 (120189499548353) false).map Grid.toRows)
def box17503_5_gram497_left : Option (Grid 11) := box17503_5_gram497_leftRows.map Grid.ofRows
theorem box17503_5_gram497_left_eq : splitChild? row17503Orientation.signs box17503_5_gram496_left 0 0 1 10 (120189499548353) false = box17503_5_gram497_left := by decide +kernel

def box17503_5_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram496_left 0 0 1 10 (120189499548353) true).map Grid.toRows)
def box17503_5_gram497_right : Option (Grid 11) := box17503_5_gram497_rightRows.map Grid.ofRows
theorem box17503_5_gram497_right_eq : splitChild? row17503Orientation.signs box17503_5_gram496_left 0 0 1 10 (120189499548353) true = box17503_5_gram497_right := by decide +kernel

def box17503_5_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram497_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_5_gram531_run0 : Option (Grid 11) := box17503_5_gram531_run0Rows.map Grid.ofRows
theorem box17503_5_gram531_run0_eq : (box17503_5_gram497_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_5_gram531_run0 := by decide +kernel

theorem box17503_5_gram531_run : box17503_5_gram497_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_5_gram531_run0 :=
  box17503_5_gram531_run0_eq

def box17503_5_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram531_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
def box17503_5_gram531_left : Option (Grid 11) := box17503_5_gram531_leftRows.map Grid.ofRows
theorem box17503_5_gram531_left_eq : splitChild? row17503Orientation.signs box17503_5_gram531_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram531_left := by decide +kernel

def box17503_5_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram531_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
def box17503_5_gram531_right : Option (Grid 11) := box17503_5_gram531_rightRows.map Grid.ofRows
theorem box17503_5_gram531_right_eq : splitChild? row17503Orientation.signs box17503_5_gram531_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram531_right := by decide +kernel

def box17503_5_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram496_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_5_gram578_run0 : Option (Grid 11) := box17503_5_gram578_run0Rows.map Grid.ofRows
theorem box17503_5_gram578_run0_eq : (box17503_5_gram496_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram578_run0 := by decide +kernel

theorem box17503_5_gram578_run : box17503_5_gram496_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram578_run0 :=
  box17503_5_gram578_run0_eq

def box17503_5_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram578_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
def box17503_5_gram578_left : Option (Grid 11) := box17503_5_gram578_leftRows.map Grid.ofRows
theorem box17503_5_gram578_left_eq : splitChild? row17503Orientation.signs box17503_5_gram578_run0 0 0 1 10 (120189499548353) false = box17503_5_gram578_left := by decide +kernel

def box17503_5_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram578_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
def box17503_5_gram578_right : Option (Grid 11) := box17503_5_gram578_rightRows.map Grid.ofRows
theorem box17503_5_gram578_right_eq : splitChild? row17503Orientation.signs box17503_5_gram578_run0 0 0 1 10 (120189499548353) true = box17503_5_gram578_right := by decide +kernel

theorem box17503_5_gram579_run : box17503_5_gram578_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram578_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram578_left

def box17503_5_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram578_left 0 0 8 10 (-120189499548354) false).map Grid.toRows)
def box17503_5_gram579_left : Option (Grid 11) := box17503_5_gram579_leftRows.map Grid.ofRows
theorem box17503_5_gram579_left_eq : splitChild? row17503Orientation.signs box17503_5_gram578_left 0 0 8 10 (-120189499548354) false = box17503_5_gram579_left := by decide +kernel

def box17503_5_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram578_left 0 0 8 10 (-120189499548354) true).map Grid.toRows)
def box17503_5_gram579_right : Option (Grid 11) := box17503_5_gram579_rightRows.map Grid.ofRows
theorem box17503_5_gram579_right_eq : splitChild? row17503Orientation.signs box17503_5_gram578_left 0 0 8 10 (-120189499548354) true = box17503_5_gram579_right := by decide +kernel

theorem box17503_5_gram653_run : box17503_5_gram451_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram451_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram451_right

def box17503_5_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram451_right 0 0 8 10 (-145725307807677) false).map Grid.toRows)
def box17503_5_gram653_left : Option (Grid 11) := box17503_5_gram653_leftRows.map Grid.ofRows
theorem box17503_5_gram653_left_eq : splitChild? row17503Orientation.signs box17503_5_gram451_right 0 0 8 10 (-145725307807677) false = box17503_5_gram653_left := by decide +kernel

def box17503_5_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram451_right 0 0 8 10 (-145725307807677) true).map Grid.toRows)
def box17503_5_gram653_right : Option (Grid 11) := box17503_5_gram653_rightRows.map Grid.ofRows
theorem box17503_5_gram653_right_eq : splitChild? row17503Orientation.signs box17503_5_gram451_right 0 0 8 10 (-145725307807677) true = box17503_5_gram653_right := by decide +kernel

theorem box17503_5_gram663_run : box17503_5_gram653_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram653_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram653_right

def box17503_5_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram653_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram663_left : Option (Grid 11) := box17503_5_gram663_leftRows.map Grid.ofRows
theorem box17503_5_gram663_left_eq : splitChild? row17503Orientation.signs box17503_5_gram653_right 0 0 1 8 (147342032273129) false = box17503_5_gram663_left := by decide +kernel

def box17503_5_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram653_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram663_right : Option (Grid 11) := box17503_5_gram663_rightRows.map Grid.ofRows
theorem box17503_5_gram663_right_eq : splitChild? row17503Orientation.signs box17503_5_gram653_right 0 0 1 8 (147342032273129) true = box17503_5_gram663_right := by decide +kernel

def box17503_5_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram663_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_5_gram664_run0 : Option (Grid 11) := box17503_5_gram664_run0Rows.map Grid.ofRows
theorem box17503_5_gram664_run0_eq : (box17503_5_gram663_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram664_run0 := by decide +kernel

theorem box17503_5_gram664_run : box17503_5_gram663_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram664_run0 :=
  box17503_5_gram664_run0_eq

def box17503_5_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram664_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
def box17503_5_gram664_left : Option (Grid 11) := box17503_5_gram664_leftRows.map Grid.ofRows
theorem box17503_5_gram664_left_eq : splitChild? row17503Orientation.signs box17503_5_gram664_run0 0 0 1 10 (171261116067000) false = box17503_5_gram664_left := by decide +kernel

def box17503_5_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram664_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
def box17503_5_gram664_right : Option (Grid 11) := box17503_5_gram664_rightRows.map Grid.ofRows
theorem box17503_5_gram664_right_eq : splitChild? row17503Orientation.signs box17503_5_gram664_run0 0 0 1 10 (171261116067000) true = box17503_5_gram664_right := by decide +kernel

theorem box17503_5_gram728_run : box17503_5_gram336_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram336_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram336_right

def box17503_5_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram336_right 0 0 1 8 (97887140219935) false).map Grid.toRows)
def box17503_5_gram728_left : Option (Grid 11) := box17503_5_gram728_leftRows.map Grid.ofRows
theorem box17503_5_gram728_left_eq : splitChild? row17503Orientation.signs box17503_5_gram336_right 0 0 1 8 (97887140219935) false = box17503_5_gram728_left := by decide +kernel

def box17503_5_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram336_right 0 0 1 8 (97887140219935) true).map Grid.toRows)
def box17503_5_gram728_right : Option (Grid 11) := box17503_5_gram728_rightRows.map Grid.ofRows
theorem box17503_5_gram728_right_eq : splitChild? row17503Orientation.signs box17503_5_gram336_right 0 0 1 8 (97887140219935) true = box17503_5_gram728_right := by decide +kernel

theorem box17503_5_gram768_run : box17503_5_gram728_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram728_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram728_right

def box17503_5_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram728_right 0 0 1 10 (145725307807677) false).map Grid.toRows)
def box17503_5_gram768_left : Option (Grid 11) := box17503_5_gram768_leftRows.map Grid.ofRows
theorem box17503_5_gram768_left_eq : splitChild? row17503Orientation.signs box17503_5_gram728_right 0 0 1 10 (145725307807677) false = box17503_5_gram768_left := by decide +kernel

def box17503_5_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram728_right 0 0 1 10 (145725307807677) true).map Grid.toRows)
def box17503_5_gram768_right : Option (Grid 11) := box17503_5_gram768_rightRows.map Grid.ofRows
theorem box17503_5_gram768_right_eq : splitChild? row17503Orientation.signs box17503_5_gram728_right 0 0 1 10 (145725307807677) true = box17503_5_gram768_right := by decide +kernel

theorem box17503_5_gram769_run : box17503_5_gram768_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram768_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram768_left

def box17503_5_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram768_left 0 0 8 10 (-43582074770383) false).map Grid.toRows)
def box17503_5_gram769_left : Option (Grid 11) := box17503_5_gram769_leftRows.map Grid.ofRows
theorem box17503_5_gram769_left_eq : splitChild? row17503Orientation.signs box17503_5_gram768_left 0 0 8 10 (-43582074770383) false = box17503_5_gram769_left := by decide +kernel

def box17503_5_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram768_left 0 0 8 10 (-43582074770383) true).map Grid.toRows)
def box17503_5_gram769_right : Option (Grid 11) := box17503_5_gram769_rightRows.map Grid.ofRows
theorem box17503_5_gram769_right_eq : splitChild? row17503Orientation.signs box17503_5_gram768_left 0 0 8 10 (-43582074770383) true = box17503_5_gram769_right := by decide +kernel

theorem box17503_5_gram770_run : box17503_5_gram769_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram769_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram769_left

def box17503_5_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram769_left 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram770_left : Option (Grid 11) := box17503_5_gram770_leftRows.map Grid.ofRows
theorem box17503_5_gram770_left_eq : splitChild? row17503Orientation.signs box17503_5_gram769_left 0 0 1 8 (147342032273129) false = box17503_5_gram770_left := by decide +kernel

def box17503_5_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram769_left 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram770_right : Option (Grid 11) := box17503_5_gram770_rightRows.map Grid.ofRows
theorem box17503_5_gram770_right_eq : splitChild? row17503Orientation.signs box17503_5_gram769_left 0 0 1 8 (147342032273129) true = box17503_5_gram770_right := by decide +kernel

def box17503_5_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram770_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_5_gram810_run0 : Option (Grid 11) := box17503_5_gram810_run0Rows.map Grid.ofRows
theorem box17503_5_gram810_run0_eq : (box17503_5_gram770_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram810_run0 := by decide +kernel

theorem box17503_5_gram810_run : box17503_5_gram770_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram810_run0 :=
  box17503_5_gram810_run0_eq

def box17503_5_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram810_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
def box17503_5_gram810_left : Option (Grid 11) := box17503_5_gram810_leftRows.map Grid.ofRows
theorem box17503_5_gram810_left_eq : splitChild? row17503Orientation.signs box17503_5_gram810_run0 0 0 1 10 (120189499548353) false = box17503_5_gram810_left := by decide +kernel

def box17503_5_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram810_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
def box17503_5_gram810_right : Option (Grid 11) := box17503_5_gram810_rightRows.map Grid.ofRows
theorem box17503_5_gram810_right_eq : splitChild? row17503Orientation.signs box17503_5_gram810_run0 0 0 1 10 (120189499548353) true = box17503_5_gram810_right := by decide +kernel

theorem box17503_5_gram811_run : box17503_5_gram810_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram810_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram810_left

def box17503_5_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram810_left 0 0 8 10 (-69117883029707) false).map Grid.toRows)
def box17503_5_gram811_left : Option (Grid 11) := box17503_5_gram811_leftRows.map Grid.ofRows
theorem box17503_5_gram811_left_eq : splitChild? row17503Orientation.signs box17503_5_gram810_left 0 0 8 10 (-69117883029707) false = box17503_5_gram811_left := by decide +kernel

def box17503_5_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram810_left 0 0 8 10 (-69117883029707) true).map Grid.toRows)
def box17503_5_gram811_right : Option (Grid 11) := box17503_5_gram811_rightRows.map Grid.ofRows
theorem box17503_5_gram811_right_eq : splitChild? row17503Orientation.signs box17503_5_gram810_left 0 0 8 10 (-69117883029707) true = box17503_5_gram811_right := by decide +kernel

def box17503_5_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram810_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_5_gram858_run0 : Option (Grid 11) := box17503_5_gram858_run0Rows.map Grid.ofRows
theorem box17503_5_gram858_run0_eq : (box17503_5_gram810_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_5_gram858_run0 := by decide +kernel

theorem box17503_5_gram858_run : box17503_5_gram810_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_5_gram858_run0 :=
  box17503_5_gram858_run0_eq

def box17503_5_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
def box17503_5_gram858_left : Option (Grid 11) := box17503_5_gram858_leftRows.map Grid.ofRows
theorem box17503_5_gram858_left_eq : splitChild? row17503Orientation.signs box17503_5_gram858_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram858_left := by decide +kernel

def box17503_5_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram858_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
def box17503_5_gram858_right : Option (Grid 11) := box17503_5_gram858_rightRows.map Grid.ofRows
theorem box17503_5_gram858_right_eq : splitChild? row17503Orientation.signs box17503_5_gram858_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram858_right := by decide +kernel

theorem box17503_5_gram917_run : box17503_5_gram769_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram769_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram769_right

def box17503_5_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram769_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram917_left : Option (Grid 11) := box17503_5_gram917_leftRows.map Grid.ofRows
theorem box17503_5_gram917_left_eq : splitChild? row17503Orientation.signs box17503_5_gram769_right 0 0 1 8 (147342032273129) false = box17503_5_gram917_left := by decide +kernel

def box17503_5_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram769_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram917_right : Option (Grid 11) := box17503_5_gram917_rightRows.map Grid.ofRows
theorem box17503_5_gram917_right_eq : splitChild? row17503Orientation.signs box17503_5_gram769_right 0 0 1 8 (147342032273129) true = box17503_5_gram917_right := by decide +kernel

def box17503_5_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram917_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_5_gram933_run0 : Option (Grid 11) := box17503_5_gram933_run0Rows.map Grid.ofRows
theorem box17503_5_gram933_run0_eq : (box17503_5_gram917_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram933_run0 := by decide +kernel

theorem box17503_5_gram933_run : box17503_5_gram917_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram933_run0 :=
  box17503_5_gram933_run0_eq

def box17503_5_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram933_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
def box17503_5_gram933_left : Option (Grid 11) := box17503_5_gram933_leftRows.map Grid.ofRows
theorem box17503_5_gram933_left_eq : splitChild? row17503Orientation.signs box17503_5_gram933_run0 0 0 1 10 (120189499548353) false = box17503_5_gram933_left := by decide +kernel

def box17503_5_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram933_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
def box17503_5_gram933_right : Option (Grid 11) := box17503_5_gram933_rightRows.map Grid.ofRows
theorem box17503_5_gram933_right_eq : splitChild? row17503Orientation.signs box17503_5_gram933_run0 0 0 1 10 (120189499548353) true = box17503_5_gram933_right := by decide +kernel

def box17503_5_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram933_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_5_gram955_run0 : Option (Grid 11) := box17503_5_gram955_run0Rows.map Grid.ofRows
theorem box17503_5_gram955_run0_eq : (box17503_5_gram933_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_5_gram955_run0 := by decide +kernel

theorem box17503_5_gram955_run : box17503_5_gram933_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_5_gram955_run0 :=
  box17503_5_gram955_run0_eq

def box17503_5_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram955_run0 0 0 8 10 (-18046266511060) false).map Grid.toRows)
def box17503_5_gram955_left : Option (Grid 11) := box17503_5_gram955_leftRows.map Grid.ofRows
theorem box17503_5_gram955_left_eq : splitChild? row17503Orientation.signs box17503_5_gram955_run0 0 0 8 10 (-18046266511060) false = box17503_5_gram955_left := by decide +kernel

def box17503_5_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram955_run0 0 0 8 10 (-18046266511060) true).map Grid.toRows)
def box17503_5_gram955_right : Option (Grid 11) := box17503_5_gram955_rightRows.map Grid.ofRows
theorem box17503_5_gram955_right_eq : splitChild? row17503Orientation.signs box17503_5_gram955_run0 0 0 8 10 (-18046266511060) true = box17503_5_gram955_right := by decide +kernel

def box17503_5_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram768_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_5_gram1002_run0 : Option (Grid 11) := box17503_5_gram1002_run0Rows.map Grid.ofRows
theorem box17503_5_gram1002_run0_eq : (box17503_5_gram768_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram1002_run0 := by decide +kernel

theorem box17503_5_gram1002_run : box17503_5_gram768_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram1002_run0 :=
  box17503_5_gram1002_run0_eq

def box17503_5_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_run0 0 0 8 10 (-43582074770383) false).map Grid.toRows)
def box17503_5_gram1002_left : Option (Grid 11) := box17503_5_gram1002_leftRows.map Grid.ofRows
theorem box17503_5_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_run0 0 0 8 10 (-43582074770383) false = box17503_5_gram1002_left := by decide +kernel

def box17503_5_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_run0 0 0 8 10 (-43582074770383) true).map Grid.toRows)
def box17503_5_gram1002_right : Option (Grid 11) := box17503_5_gram1002_rightRows.map Grid.ofRows
theorem box17503_5_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_run0 0 0 8 10 (-43582074770383) true = box17503_5_gram1002_right := by decide +kernel

theorem box17503_5_gram1003_run : box17503_5_gram1002_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1002_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1002_left

def box17503_5_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_left 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram1003_left : Option (Grid 11) := box17503_5_gram1003_leftRows.map Grid.ofRows
theorem box17503_5_gram1003_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_left 0 0 1 8 (147342032273129) false = box17503_5_gram1003_left := by decide +kernel

def box17503_5_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_left 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram1003_right : Option (Grid 11) := box17503_5_gram1003_rightRows.map Grid.ofRows
theorem box17503_5_gram1003_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_left 0 0 1 8 (147342032273129) true = box17503_5_gram1003_right := by decide +kernel

theorem box17503_5_gram1004_run : box17503_5_gram1003_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1003_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1003_left

def box17503_5_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1003_left 0 0 1 10 (171261116067000) false).map Grid.toRows)
def box17503_5_gram1004_left : Option (Grid 11) := box17503_5_gram1004_leftRows.map Grid.ofRows
theorem box17503_5_gram1004_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1003_left 0 0 1 10 (171261116067000) false = box17503_5_gram1004_left := by decide +kernel

def box17503_5_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1003_left 0 0 1 10 (171261116067000) true).map Grid.toRows)
def box17503_5_gram1004_right : Option (Grid 11) := box17503_5_gram1004_rightRows.map Grid.ofRows
theorem box17503_5_gram1004_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1003_left 0 0 1 10 (171261116067000) true = box17503_5_gram1004_right := by decide +kernel

def box17503_5_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1004_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_5_gram1048_run0 : Option (Grid 11) := box17503_5_gram1048_run0Rows.map Grid.ofRows
theorem box17503_5_gram1048_run0_eq : (box17503_5_gram1004_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram1048_run0 := by decide +kernel

theorem box17503_5_gram1048_run : box17503_5_gram1004_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram1048_run0 :=
  box17503_5_gram1048_run0_eq

def box17503_5_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_run0 0 0 8 10 (-69117883029707) false).map Grid.toRows)
def box17503_5_gram1048_left : Option (Grid 11) := box17503_5_gram1048_leftRows.map Grid.ofRows
theorem box17503_5_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_run0 0 0 8 10 (-69117883029707) false = box17503_5_gram1048_left := by decide +kernel

def box17503_5_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_run0 0 0 8 10 (-69117883029707) true).map Grid.toRows)
def box17503_5_gram1048_right : Option (Grid 11) := box17503_5_gram1048_rightRows.map Grid.ofRows
theorem box17503_5_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_run0 0 0 8 10 (-69117883029707) true = box17503_5_gram1048_right := by decide +kernel

def box17503_5_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1003_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_5_gram1095_run0 : Option (Grid 11) := box17503_5_gram1095_run0Rows.map Grid.ofRows
theorem box17503_5_gram1095_run0_eq : (box17503_5_gram1003_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram1095_run0 := by decide +kernel

theorem box17503_5_gram1095_run : box17503_5_gram1003_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram1095_run0 :=
  box17503_5_gram1095_run0_eq

def box17503_5_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1095_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
def box17503_5_gram1095_left : Option (Grid 11) := box17503_5_gram1095_leftRows.map Grid.ofRows
theorem box17503_5_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1095_run0 0 0 1 10 (171261116067000) false = box17503_5_gram1095_left := by decide +kernel

def box17503_5_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1095_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
def box17503_5_gram1095_right : Option (Grid 11) := box17503_5_gram1095_rightRows.map Grid.ofRows
theorem box17503_5_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1095_run0 0 0 1 10 (171261116067000) true = box17503_5_gram1095_right := by decide +kernel

theorem box17503_5_gram1146_run : box17503_5_gram1002_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1002_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1002_right

def box17503_5_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_right 0 0 1 8 (147342032273129) false).map Grid.toRows)
def box17503_5_gram1146_left : Option (Grid 11) := box17503_5_gram1146_leftRows.map Grid.ofRows
theorem box17503_5_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_right 0 0 1 8 (147342032273129) false = box17503_5_gram1146_left := by decide +kernel

def box17503_5_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1002_right 0 0 1 8 (147342032273129) true).map Grid.toRows)
def box17503_5_gram1146_right : Option (Grid 11) := box17503_5_gram1146_rightRows.map Grid.ofRows
theorem box17503_5_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1002_right 0 0 1 8 (147342032273129) true = box17503_5_gram1146_right := by decide +kernel

theorem box17503_5_gram1147_run : box17503_5_gram1146_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1146_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1146_left

def box17503_5_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1146_left 0 0 1 10 (171261116067000) false).map Grid.toRows)
def box17503_5_gram1147_left : Option (Grid 11) := box17503_5_gram1147_leftRows.map Grid.ofRows
theorem box17503_5_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1146_left 0 0 1 10 (171261116067000) false = box17503_5_gram1147_left := by decide +kernel

def box17503_5_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1146_left 0 0 1 10 (171261116067000) true).map Grid.toRows)
def box17503_5_gram1147_right : Option (Grid 11) := box17503_5_gram1147_rightRows.map Grid.ofRows
theorem box17503_5_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1146_left 0 0 1 10 (171261116067000) true = box17503_5_gram1147_right := by decide +kernel

theorem box17503_5_gram1192_run : box17503_5_gram1146_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1146_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1146_right

def box17503_5_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1146_right 0 0 1 10 (171261116067000) false).map Grid.toRows)
def box17503_5_gram1192_left : Option (Grid 11) := box17503_5_gram1192_leftRows.map Grid.ofRows
theorem box17503_5_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1146_right 0 0 1 10 (171261116067000) false = box17503_5_gram1192_left := by decide +kernel

def box17503_5_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1146_right 0 0 1 10 (171261116067000) true).map Grid.toRows)
def box17503_5_gram1192_right : Option (Grid 11) := box17503_5_gram1192_rightRows.map Grid.ofRows
theorem box17503_5_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1146_right 0 0 1 10 (171261116067000) true = box17503_5_gram1192_right := by decide +kernel

def box17503_5_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1192_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_5_gram1193_run0 : Option (Grid 11) := box17503_5_gram1193_run0Rows.map Grid.ofRows
theorem box17503_5_gram1193_run0_eq : (box17503_5_gram1192_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram1193_run0 := by decide +kernel

theorem box17503_5_gram1193_run : box17503_5_gram1192_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram1193_run0 :=
  box17503_5_gram1193_run0_eq

def box17503_5_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1193_run0 0 0 8 10 (-18046266511060) false).map Grid.toRows)
def box17503_5_gram1193_left : Option (Grid 11) := box17503_5_gram1193_leftRows.map Grid.ofRows
theorem box17503_5_gram1193_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1193_run0 0 0 8 10 (-18046266511060) false = box17503_5_gram1193_left := by decide +kernel

def box17503_5_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1193_run0 0 0 8 10 (-18046266511060) true).map Grid.toRows)
def box17503_5_gram1193_right : Option (Grid 11) := box17503_5_gram1193_rightRows.map Grid.ofRows
theorem box17503_5_gram1193_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1193_run0 0 0 8 10 (-18046266511060) true = box17503_5_gram1193_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
