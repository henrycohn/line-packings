module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (196796924326324, 197226789392319)))).map Grid.toRows)
def box17503_6_start : Option (Grid 11) := box17503_6_startRows.map Grid.ofRows
theorem box17503_6_start_eq : (some (angleStart row17503Pattern row17503Cuts (196796924326324, 197226789392319))) = box17503_6_start := by decide +kernel

def box17503_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210))).map Grid.toRows)
def box17503_6_gram0_run0 : Option (Grid 11) := box17503_6_gram0_run0Rows.map Grid.ofRows
theorem box17503_6_gram0_run0_eq : (box17503_6_start.bind (run row17503Orientation.signs 8 0x612021303210213032102130321021303210403121303210)) = box17503_6_gram0_run0 := by decide +kernel

def box17503_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130))).map Grid.toRows)
def box17503_6_gram0_run8 : Option (Grid 11) := box17503_6_gram0_run8Rows.map Grid.ofRows
theorem box17503_6_gram0_run8_eq : (box17503_6_gram0_run0.bind (run row17503Orientation.signs 4 0x6120213032102130)) = box17503_6_gram0_run8 := by decide +kernel

theorem box17503_6_gram0_run : box17503_6_start.bind (run row17503Orientation.signs 12 0x612021303210213032102130321021303210403121303210) = box17503_6_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x612021303210213032102130321021303210403121303210 box17503_6_gram0_run0_eq (box17503_6_gram0_run8_eq)

def box17503_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram0_run8 0 0 1 10 (95469058943211) false).map Grid.toRows)
def box17503_6_gram0_left : Option (Grid 11) := box17503_6_gram0_leftRows.map Grid.ofRows
theorem box17503_6_gram0_left_eq : splitChild? row17503Orientation.signs box17503_6_gram0_run8 0 0 1 10 (95469058943211) false = box17503_6_gram0_left := by decide +kernel

def box17503_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram0_run8 0 0 1 10 (95469058943211) true).map Grid.toRows)
def box17503_6_gram0_right : Option (Grid 11) := box17503_6_gram0_rightRows.map Grid.ofRows
theorem box17503_6_gram0_right_eq : splitChild? row17503Orientation.signs box17503_6_gram0_run8 0 0 1 10 (95469058943211) true = box17503_6_gram0_right := by decide +kernel

theorem box17503_6_gram1_run : box17503_6_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram0_left

def box17503_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram0_left 0 0 8 10 (-95469058943212) false).map Grid.toRows)
def box17503_6_gram1_left : Option (Grid 11) := box17503_6_gram1_leftRows.map Grid.ofRows
theorem box17503_6_gram1_left_eq : splitChild? row17503Orientation.signs box17503_6_gram0_left 0 0 8 10 (-95469058943212) false = box17503_6_gram1_left := by decide +kernel

def box17503_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram0_left 0 0 8 10 (-95469058943212) true).map Grid.toRows)
def box17503_6_gram1_right : Option (Grid 11) := box17503_6_gram1_rightRows.map Grid.ofRows
theorem box17503_6_gram1_right_eq : splitChild? row17503Orientation.signs box17503_6_gram0_left 0 0 8 10 (-95469058943212) true = box17503_6_gram1_right := by decide +kernel

def box17503_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_6_gram2_run0 : Option (Grid 11) := box17503_6_gram2_run0Rows.map Grid.ofRows
theorem box17503_6_gram2_run0_eq : (box17503_6_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_6_gram2_run0 := by decide +kernel

theorem box17503_6_gram2_run : box17503_6_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_6_gram2_run0 :=
  box17503_6_gram2_run0_eq

def box17503_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram2_run0 0 0 1 8 (98652091745646) false).map Grid.toRows)
def box17503_6_gram2_left : Option (Grid 11) := box17503_6_gram2_leftRows.map Grid.ofRows
theorem box17503_6_gram2_left_eq : splitChild? row17503Orientation.signs box17503_6_gram2_run0 0 0 1 8 (98652091745646) false = box17503_6_gram2_left := by decide +kernel

def box17503_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram2_run0 0 0 1 8 (98652091745646) true).map Grid.toRows)
def box17503_6_gram2_right : Option (Grid 11) := box17503_6_gram2_rightRows.map Grid.ofRows
theorem box17503_6_gram2_right_eq : splitChild? row17503Orientation.signs box17503_6_gram2_run0 0 0 1 8 (98652091745646) true = box17503_6_gram2_right := by decide +kernel

theorem box17503_6_gram28_run : box17503_6_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram2_right

def box17503_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram2_right 0 0 1 10 (44590193718657) false).map Grid.toRows)
def box17503_6_gram28_left : Option (Grid 11) := box17503_6_gram28_leftRows.map Grid.ofRows
theorem box17503_6_gram28_left_eq : splitChild? row17503Orientation.signs box17503_6_gram2_right 0 0 1 10 (44590193718657) false = box17503_6_gram28_left := by decide +kernel

def box17503_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram2_right 0 0 1 10 (44590193718657) true).map Grid.toRows)
def box17503_6_gram28_right : Option (Grid 11) := box17503_6_gram28_rightRows.map Grid.ofRows
theorem box17503_6_gram28_right_eq : splitChild? row17503Orientation.signs box17503_6_gram2_right 0 0 1 10 (44590193718657) true = box17503_6_gram28_right := by decide +kernel

def box17503_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram28_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_6_gram29_run0 : Option (Grid 11) := box17503_6_gram29_run0Rows.map Grid.ofRows
theorem box17503_6_gram29_run0_eq : (box17503_6_gram28_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_6_gram29_run0 := by decide +kernel

theorem box17503_6_gram29_run : box17503_6_gram28_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_6_gram29_run0 :=
  box17503_6_gram29_run0_eq

def box17503_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram29_run0 0 0 8 10 (-146347924167766) false).map Grid.toRows)
def box17503_6_gram29_left : Option (Grid 11) := box17503_6_gram29_leftRows.map Grid.ofRows
theorem box17503_6_gram29_left_eq : splitChild? row17503Orientation.signs box17503_6_gram29_run0 0 0 8 10 (-146347924167766) false = box17503_6_gram29_left := by decide +kernel

def box17503_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram29_run0 0 0 8 10 (-146347924167766) true).map Grid.toRows)
def box17503_6_gram29_right : Option (Grid 11) := box17503_6_gram29_rightRows.map Grid.ofRows
theorem box17503_6_gram29_right_eq : splitChild? row17503Orientation.signs box17503_6_gram29_run0 0 0 8 10 (-146347924167766) true = box17503_6_gram29_right := by decide +kernel

theorem box17503_6_gram90_run : box17503_6_gram28_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram28_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram28_right

def box17503_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram28_right 0 0 8 10 (-146347924167766) false).map Grid.toRows)
def box17503_6_gram90_left : Option (Grid 11) := box17503_6_gram90_leftRows.map Grid.ofRows
theorem box17503_6_gram90_left_eq : splitChild? row17503Orientation.signs box17503_6_gram28_right 0 0 8 10 (-146347924167766) false = box17503_6_gram90_left := by decide +kernel

def box17503_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram28_right 0 0 8 10 (-146347924167766) true).map Grid.toRows)
def box17503_6_gram90_right : Option (Grid 11) := box17503_6_gram90_rightRows.map Grid.ofRows
theorem box17503_6_gram90_right_eq : splitChild? row17503Orientation.signs box17503_6_gram28_right 0 0 8 10 (-146347924167766) true = box17503_6_gram90_right := by decide +kernel

def box17503_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram90_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_6_gram91_run0 : Option (Grid 11) := box17503_6_gram91_run0Rows.map Grid.ofRows
theorem box17503_6_gram91_run0_eq : (box17503_6_gram90_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a285)) = box17503_6_gram91_run0 := by decide +kernel

def box17503_6_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram91_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_6_gram91_run8 : Option (Grid 11) := box17503_6_gram91_run8Rows.map Grid.ofRows
theorem box17503_6_gram91_run8_eq : (box17503_6_gram91_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram91_run8 := by decide +kernel

theorem box17503_6_gram91_run : box17503_6_gram90_left.bind (run row17503Orientation.signs 9 0xa28582a5a28582a5a28582a5a28582a5a285) = box17503_6_gram91_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a5a28582a5a28582a5a28582a5a285 box17503_6_gram91_run0_eq (box17503_6_gram91_run8_eq)

def box17503_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram91_run8 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram91_left : Option (Grid 11) := box17503_6_gram91_leftRows.map Grid.ofRows
theorem box17503_6_gram91_left_eq : splitChild? row17503Orientation.signs box17503_6_gram91_run8 0 0 1 8 (147939440568982) false = box17503_6_gram91_left := by decide +kernel

def box17503_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram91_run8 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram91_right : Option (Grid 11) := box17503_6_gram91_rightRows.map Grid.ofRows
theorem box17503_6_gram91_right_eq : splitChild? row17503Orientation.signs box17503_6_gram91_run8 0 0 1 8 (147939440568982) true = box17503_6_gram91_right := by decide +kernel

theorem box17503_6_gram176_run : box17503_6_gram90_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram90_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram90_right

def box17503_6_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram90_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram176_left : Option (Grid 11) := box17503_6_gram176_leftRows.map Grid.ofRows
theorem box17503_6_gram176_left_eq : splitChild? row17503Orientation.signs box17503_6_gram90_right 0 0 1 8 (147939440568982) false = box17503_6_gram176_left := by decide +kernel

def box17503_6_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram90_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram176_right : Option (Grid 11) := box17503_6_gram176_rightRows.map Grid.ofRows
theorem box17503_6_gram176_right_eq : splitChild? row17503Orientation.signs box17503_6_gram90_right 0 0 1 8 (147939440568982) true = box17503_6_gram176_right := by decide +kernel

def box17503_6_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram176_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_6_gram200_run0 : Option (Grid 11) := box17503_6_gram200_run0Rows.map Grid.ofRows
theorem box17503_6_gram200_run0_eq : (box17503_6_gram176_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram200_run0 := by decide +kernel

theorem box17503_6_gram200_run : box17503_6_gram176_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram200_run0 :=
  box17503_6_gram200_run0_eq

def box17503_6_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram200_run0 0 0 1 10 (70029626330934) false).map Grid.toRows)
def box17503_6_gram200_left : Option (Grid 11) := box17503_6_gram200_leftRows.map Grid.ofRows
theorem box17503_6_gram200_left_eq : splitChild? row17503Orientation.signs box17503_6_gram200_run0 0 0 1 10 (70029626330934) false = box17503_6_gram200_left := by decide +kernel

def box17503_6_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram200_run0 0 0 1 10 (70029626330934) true).map Grid.toRows)
def box17503_6_gram200_right : Option (Grid 11) := box17503_6_gram200_rightRows.map Grid.ofRows
theorem box17503_6_gram200_right_eq : splitChild? row17503Orientation.signs box17503_6_gram200_run0 0 0 1 10 (70029626330934) true = box17503_6_gram200_right := by decide +kernel

def box17503_6_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram200_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
def box17503_6_gram236_run0 : Option (Grid 11) := box17503_6_gram236_run0Rows.map Grid.ofRows
theorem box17503_6_gram236_run0_eq : (box17503_6_gram200_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_6_gram236_run0 := by decide +kernel

theorem box17503_6_gram236_run : box17503_6_gram200_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_6_gram236_run0 :=
  box17503_6_gram236_run0_eq

def box17503_6_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram236_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
def box17503_6_gram236_left : Option (Grid 11) := box17503_6_gram236_leftRows.map Grid.ofRows
theorem box17503_6_gram236_left_eq : splitChild? row17503Orientation.signs box17503_6_gram236_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram236_left := by decide +kernel

def box17503_6_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram236_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
def box17503_6_gram236_right : Option (Grid 11) := box17503_6_gram236_rightRows.map Grid.ofRows
theorem box17503_6_gram236_right_eq : splitChild? row17503Orientation.signs box17503_6_gram236_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram236_right := by decide +kernel

theorem box17503_6_gram291_run : box17503_6_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1_right

def box17503_6_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1_right 0 0 1 8 (98652091745646) false).map Grid.toRows)
def box17503_6_gram291_left : Option (Grid 11) := box17503_6_gram291_leftRows.map Grid.ofRows
theorem box17503_6_gram291_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1_right 0 0 1 8 (98652091745646) false = box17503_6_gram291_left := by decide +kernel

def box17503_6_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1_right 0 0 1 8 (98652091745646) true).map Grid.toRows)
def box17503_6_gram291_right : Option (Grid 11) := box17503_6_gram291_rightRows.map Grid.ofRows
theorem box17503_6_gram291_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1_right 0 0 1 8 (98652091745646) true = box17503_6_gram291_right := by decide +kernel

theorem box17503_6_gram295_run : box17503_6_gram291_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram291_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram291_right

def box17503_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram291_right 0 0 8 10 (-44590193718658) false).map Grid.toRows)
def box17503_6_gram295_left : Option (Grid 11) := box17503_6_gram295_leftRows.map Grid.ofRows
theorem box17503_6_gram295_left_eq : splitChild? row17503Orientation.signs box17503_6_gram291_right 0 0 8 10 (-44590193718658) false = box17503_6_gram295_left := by decide +kernel

def box17503_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram291_right 0 0 8 10 (-44590193718658) true).map Grid.toRows)
def box17503_6_gram295_right : Option (Grid 11) := box17503_6_gram295_rightRows.map Grid.ofRows
theorem box17503_6_gram295_right_eq : splitChild? row17503Orientation.signs box17503_6_gram291_right 0 0 8 10 (-44590193718658) true = box17503_6_gram295_right := by decide +kernel

theorem box17503_6_gram296_run : box17503_6_gram295_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram295_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram295_left

def box17503_6_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram295_left 0 0 1 10 (44590193718657) false).map Grid.toRows)
def box17503_6_gram296_left : Option (Grid 11) := box17503_6_gram296_leftRows.map Grid.ofRows
theorem box17503_6_gram296_left_eq : splitChild? row17503Orientation.signs box17503_6_gram295_left 0 0 1 10 (44590193718657) false = box17503_6_gram296_left := by decide +kernel

def box17503_6_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram295_left 0 0 1 10 (44590193718657) true).map Grid.toRows)
def box17503_6_gram296_right : Option (Grid 11) := box17503_6_gram296_rightRows.map Grid.ofRows
theorem box17503_6_gram296_right_eq : splitChild? row17503Orientation.signs box17503_6_gram295_left 0 0 1 10 (44590193718657) true = box17503_6_gram296_right := by decide +kernel

def box17503_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_6_gram364_run0 : Option (Grid 11) := box17503_6_gram364_run0Rows.map Grid.ofRows
theorem box17503_6_gram364_run0_eq : (box17503_6_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_6_gram364_run0 := by decide +kernel

theorem box17503_6_gram364_run : box17503_6_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_6_gram364_run0 :=
  box17503_6_gram364_run0_eq

def box17503_6_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram364_run0 0 0 8 10 (-95469058943212) false).map Grid.toRows)
def box17503_6_gram364_left : Option (Grid 11) := box17503_6_gram364_leftRows.map Grid.ofRows
theorem box17503_6_gram364_left_eq : splitChild? row17503Orientation.signs box17503_6_gram364_run0 0 0 8 10 (-95469058943212) false = box17503_6_gram364_left := by decide +kernel

def box17503_6_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram364_run0 0 0 8 10 (-95469058943212) true).map Grid.toRows)
def box17503_6_gram364_right : Option (Grid 11) := box17503_6_gram364_rightRows.map Grid.ofRows
theorem box17503_6_gram364_right_eq : splitChild? row17503Orientation.signs box17503_6_gram364_run0 0 0 8 10 (-95469058943212) true = box17503_6_gram364_right := by decide +kernel

def box17503_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram364_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_6_gram365_run0 : Option (Grid 11) := box17503_6_gram365_run0Rows.map Grid.ofRows
theorem box17503_6_gram365_run0_eq : (box17503_6_gram364_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_6_gram365_run0 := by decide +kernel

theorem box17503_6_gram365_run : box17503_6_gram364_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_6_gram365_run0 :=
  box17503_6_gram365_run0_eq

def box17503_6_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram365_run0 0 0 1 8 (98652091745646) false).map Grid.toRows)
def box17503_6_gram365_left : Option (Grid 11) := box17503_6_gram365_leftRows.map Grid.ofRows
theorem box17503_6_gram365_left_eq : splitChild? row17503Orientation.signs box17503_6_gram365_run0 0 0 1 8 (98652091745646) false = box17503_6_gram365_left := by decide +kernel

def box17503_6_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram365_run0 0 0 1 8 (98652091745646) true).map Grid.toRows)
def box17503_6_gram365_right : Option (Grid 11) := box17503_6_gram365_rightRows.map Grid.ofRows
theorem box17503_6_gram365_right_eq : splitChild? row17503Orientation.signs box17503_6_gram365_run0 0 0 1 8 (98652091745646) true = box17503_6_gram365_right := by decide +kernel

def box17503_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram365_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_6_gram366_run0 : Option (Grid 11) := box17503_6_gram366_run0Rows.map Grid.ofRows
theorem box17503_6_gram366_run0_eq : (box17503_6_gram365_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_6_gram366_run0 := by decide +kernel

theorem box17503_6_gram366_run : box17503_6_gram365_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_6_gram366_run0 :=
  box17503_6_gram366_run0_eq

def box17503_6_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram366_run0 0 0 1 10 (146347924167765) false).map Grid.toRows)
def box17503_6_gram366_left : Option (Grid 11) := box17503_6_gram366_leftRows.map Grid.ofRows
theorem box17503_6_gram366_left_eq : splitChild? row17503Orientation.signs box17503_6_gram366_run0 0 0 1 10 (146347924167765) false = box17503_6_gram366_left := by decide +kernel

def box17503_6_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram366_run0 0 0 1 10 (146347924167765) true).map Grid.toRows)
def box17503_6_gram366_right : Option (Grid 11) := box17503_6_gram366_rightRows.map Grid.ofRows
theorem box17503_6_gram366_right_eq : splitChild? row17503Orientation.signs box17503_6_gram366_run0 0 0 1 10 (146347924167765) true = box17503_6_gram366_right := by decide +kernel

def box17503_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram366_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_6_gram418_run0 : Option (Grid 11) := box17503_6_gram418_run0Rows.map Grid.ofRows
theorem box17503_6_gram418_run0_eq : (box17503_6_gram366_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram418_run0 := by decide +kernel

theorem box17503_6_gram418_run : box17503_6_gram366_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram418_run0 :=
  box17503_6_gram418_run0_eq

def box17503_6_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram418_run0 0 0 8 10 (-146347924167766) false).map Grid.toRows)
def box17503_6_gram418_left : Option (Grid 11) := box17503_6_gram418_leftRows.map Grid.ofRows
theorem box17503_6_gram418_left_eq : splitChild? row17503Orientation.signs box17503_6_gram418_run0 0 0 8 10 (-146347924167766) false = box17503_6_gram418_left := by decide +kernel

def box17503_6_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram418_run0 0 0 8 10 (-146347924167766) true).map Grid.toRows)
def box17503_6_gram418_right : Option (Grid 11) := box17503_6_gram418_rightRows.map Grid.ofRows
theorem box17503_6_gram418_right_eq : splitChild? row17503Orientation.signs box17503_6_gram418_run0 0 0 8 10 (-146347924167766) true = box17503_6_gram418_right := by decide +kernel

theorem box17503_6_gram442_run : box17503_6_gram418_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram418_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram418_right

def box17503_6_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram418_right 0 0 1 8 (49364742922310) false).map Grid.toRows)
def box17503_6_gram442_left : Option (Grid 11) := box17503_6_gram442_leftRows.map Grid.ofRows
theorem box17503_6_gram442_left_eq : splitChild? row17503Orientation.signs box17503_6_gram418_right 0 0 1 8 (49364742922310) false = box17503_6_gram442_left := by decide +kernel

def box17503_6_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram418_right 0 0 1 8 (49364742922310) true).map Grid.toRows)
def box17503_6_gram442_right : Option (Grid 11) := box17503_6_gram442_rightRows.map Grid.ofRows
theorem box17503_6_gram442_right_eq : splitChild? row17503Orientation.signs box17503_6_gram418_right 0 0 1 8 (49364742922310) true = box17503_6_gram442_right := by decide +kernel

theorem box17503_6_gram487_run : box17503_6_gram365_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram365_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram365_right

def box17503_6_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram365_right 0 0 1 10 (146347924167765) false).map Grid.toRows)
def box17503_6_gram487_left : Option (Grid 11) := box17503_6_gram487_leftRows.map Grid.ofRows
theorem box17503_6_gram487_left_eq : splitChild? row17503Orientation.signs box17503_6_gram365_right 0 0 1 10 (146347924167765) false = box17503_6_gram487_left := by decide +kernel

def box17503_6_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram365_right 0 0 1 10 (146347924167765) true).map Grid.toRows)
def box17503_6_gram487_right : Option (Grid 11) := box17503_6_gram487_rightRows.map Grid.ofRows
theorem box17503_6_gram487_right_eq : splitChild? row17503Orientation.signs box17503_6_gram365_right 0 0 1 10 (146347924167765) true = box17503_6_gram487_right := by decide +kernel

theorem box17503_6_gram488_run : box17503_6_gram487_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram487_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram487_left

def box17503_6_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram487_left 0 0 8 10 (-146347924167766) false).map Grid.toRows)
def box17503_6_gram488_left : Option (Grid 11) := box17503_6_gram488_leftRows.map Grid.ofRows
theorem box17503_6_gram488_left_eq : splitChild? row17503Orientation.signs box17503_6_gram487_left 0 0 8 10 (-146347924167766) false = box17503_6_gram488_left := by decide +kernel

def box17503_6_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram487_left 0 0 8 10 (-146347924167766) true).map Grid.toRows)
def box17503_6_gram488_right : Option (Grid 11) := box17503_6_gram488_rightRows.map Grid.ofRows
theorem box17503_6_gram488_right_eq : splitChild? row17503Orientation.signs box17503_6_gram487_left 0 0 8 10 (-146347924167766) true = box17503_6_gram488_right := by decide +kernel

theorem box17503_6_gram530_run : box17503_6_gram488_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram488_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram488_right

def box17503_6_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram488_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram530_left : Option (Grid 11) := box17503_6_gram530_leftRows.map Grid.ofRows
theorem box17503_6_gram530_left_eq : splitChild? row17503Orientation.signs box17503_6_gram488_right 0 0 1 8 (147939440568982) false = box17503_6_gram530_left := by decide +kernel

def box17503_6_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram488_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram530_right : Option (Grid 11) := box17503_6_gram530_rightRows.map Grid.ofRows
theorem box17503_6_gram530_right_eq : splitChild? row17503Orientation.signs box17503_6_gram488_right 0 0 1 8 (147939440568982) true = box17503_6_gram530_right := by decide +kernel

theorem box17503_6_gram531_run : box17503_6_gram530_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram530_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram530_left

def box17503_6_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram530_left 0 0 1 10 (120908491555488) false).map Grid.toRows)
def box17503_6_gram531_left : Option (Grid 11) := box17503_6_gram531_leftRows.map Grid.ofRows
theorem box17503_6_gram531_left_eq : splitChild? row17503Orientation.signs box17503_6_gram530_left 0 0 1 10 (120908491555488) false = box17503_6_gram531_left := by decide +kernel

def box17503_6_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram530_left 0 0 1 10 (120908491555488) true).map Grid.toRows)
def box17503_6_gram531_right : Option (Grid 11) := box17503_6_gram531_rightRows.map Grid.ofRows
theorem box17503_6_gram531_right_eq : splitChild? row17503Orientation.signs box17503_6_gram530_left 0 0 1 10 (120908491555488) true = box17503_6_gram531_right := by decide +kernel

def box17503_6_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram531_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_6_gram567_run0 : Option (Grid 11) := box17503_6_gram567_run0Rows.map Grid.ofRows
theorem box17503_6_gram567_run0_eq : (box17503_6_gram531_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram567_run0 := by decide +kernel

theorem box17503_6_gram567_run : box17503_6_gram531_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram567_run0 :=
  box17503_6_gram567_run0_eq

def box17503_6_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram567_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
def box17503_6_gram567_left : Option (Grid 11) := box17503_6_gram567_leftRows.map Grid.ofRows
theorem box17503_6_gram567_left_eq : splitChild? row17503Orientation.signs box17503_6_gram567_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram567_left := by decide +kernel

def box17503_6_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram567_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
def box17503_6_gram567_right : Option (Grid 11) := box17503_6_gram567_rightRows.map Grid.ofRows
theorem box17503_6_gram567_right_eq : splitChild? row17503Orientation.signs box17503_6_gram567_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram567_right := by decide +kernel

def box17503_6_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram530_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_6_gram616_run0 : Option (Grid 11) := box17503_6_gram616_run0Rows.map Grid.ofRows
theorem box17503_6_gram616_run0_eq : (box17503_6_gram530_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram616_run0 := by decide +kernel

theorem box17503_6_gram616_run : box17503_6_gram530_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram616_run0 :=
  box17503_6_gram616_run0_eq

def box17503_6_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram616_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
def box17503_6_gram616_left : Option (Grid 11) := box17503_6_gram616_leftRows.map Grid.ofRows
theorem box17503_6_gram616_left_eq : splitChild? row17503Orientation.signs box17503_6_gram616_run0 0 0 1 10 (120908491555488) false = box17503_6_gram616_left := by decide +kernel

def box17503_6_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram616_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
def box17503_6_gram616_right : Option (Grid 11) := box17503_6_gram616_rightRows.map Grid.ofRows
theorem box17503_6_gram616_right_eq : splitChild? row17503Orientation.signs box17503_6_gram616_run0 0 0 1 10 (120908491555488) true = box17503_6_gram616_right := by decide +kernel

theorem box17503_6_gram617_run : box17503_6_gram616_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram616_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram616_left

def box17503_6_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram616_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
def box17503_6_gram617_left : Option (Grid 11) := box17503_6_gram617_leftRows.map Grid.ofRows
theorem box17503_6_gram617_left_eq : splitChild? row17503Orientation.signs box17503_6_gram616_left 0 0 8 10 (-120908491555489) false = box17503_6_gram617_left := by decide +kernel

def box17503_6_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram616_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
def box17503_6_gram617_right : Option (Grid 11) := box17503_6_gram617_rightRows.map Grid.ofRows
theorem box17503_6_gram617_right_eq : splitChild? row17503Orientation.signs box17503_6_gram616_left 0 0 8 10 (-120908491555489) true = box17503_6_gram617_right := by decide +kernel

theorem box17503_6_gram695_run : box17503_6_gram487_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram487_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram487_right

def box17503_6_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram487_right 0 0 8 10 (-146347924167766) false).map Grid.toRows)
def box17503_6_gram695_left : Option (Grid 11) := box17503_6_gram695_leftRows.map Grid.ofRows
theorem box17503_6_gram695_left_eq : splitChild? row17503Orientation.signs box17503_6_gram487_right 0 0 8 10 (-146347924167766) false = box17503_6_gram695_left := by decide +kernel

def box17503_6_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram487_right 0 0 8 10 (-146347924167766) true).map Grid.toRows)
def box17503_6_gram695_right : Option (Grid 11) := box17503_6_gram695_rightRows.map Grid.ofRows
theorem box17503_6_gram695_right_eq : splitChild? row17503Orientation.signs box17503_6_gram487_right 0 0 8 10 (-146347924167766) true = box17503_6_gram695_right := by decide +kernel

theorem box17503_6_gram703_run : box17503_6_gram695_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram695_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram695_right

def box17503_6_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram695_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram703_left : Option (Grid 11) := box17503_6_gram703_leftRows.map Grid.ofRows
theorem box17503_6_gram703_left_eq : splitChild? row17503Orientation.signs box17503_6_gram695_right 0 0 1 8 (147939440568982) false = box17503_6_gram703_left := by decide +kernel

def box17503_6_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram695_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram703_right : Option (Grid 11) := box17503_6_gram703_rightRows.map Grid.ofRows
theorem box17503_6_gram703_right_eq : splitChild? row17503Orientation.signs box17503_6_gram695_right 0 0 1 8 (147939440568982) true = box17503_6_gram703_right := by decide +kernel

def box17503_6_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram703_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_6_gram704_run0 : Option (Grid 11) := box17503_6_gram704_run0Rows.map Grid.ofRows
theorem box17503_6_gram704_run0_eq : (box17503_6_gram703_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram704_run0 := by decide +kernel

theorem box17503_6_gram704_run : box17503_6_gram703_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram704_run0 :=
  box17503_6_gram704_run0_eq

def box17503_6_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram704_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
def box17503_6_gram704_left : Option (Grid 11) := box17503_6_gram704_leftRows.map Grid.ofRows
theorem box17503_6_gram704_left_eq : splitChild? row17503Orientation.signs box17503_6_gram704_run0 0 0 1 10 (171787356780042) false = box17503_6_gram704_left := by decide +kernel

def box17503_6_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram704_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
def box17503_6_gram704_right : Option (Grid 11) := box17503_6_gram704_rightRows.map Grid.ofRows
theorem box17503_6_gram704_right_eq : splitChild? row17503Orientation.signs box17503_6_gram704_run0 0 0 1 10 (171787356780042) true = box17503_6_gram704_right := by decide +kernel

theorem box17503_6_gram705_run : box17503_6_gram704_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram704_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram704_left

def box17503_6_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram704_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
def box17503_6_gram705_left : Option (Grid 11) := box17503_6_gram705_leftRows.map Grid.ofRows
theorem box17503_6_gram705_left_eq : splitChild? row17503Orientation.signs box17503_6_gram704_left 0 0 8 10 (-120908491555489) false = box17503_6_gram705_left := by decide +kernel

def box17503_6_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram704_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
def box17503_6_gram705_right : Option (Grid 11) := box17503_6_gram705_rightRows.map Grid.ofRows
theorem box17503_6_gram705_right_eq : splitChild? row17503Orientation.signs box17503_6_gram704_left 0 0 8 10 (-120908491555489) true = box17503_6_gram705_right := by decide +kernel

theorem box17503_6_gram768_run : box17503_6_gram364_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram364_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram364_right

def box17503_6_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram364_right 0 0 1 8 (98652091745646) false).map Grid.toRows)
def box17503_6_gram768_left : Option (Grid 11) := box17503_6_gram768_leftRows.map Grid.ofRows
theorem box17503_6_gram768_left_eq : splitChild? row17503Orientation.signs box17503_6_gram364_right 0 0 1 8 (98652091745646) false = box17503_6_gram768_left := by decide +kernel

def box17503_6_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram364_right 0 0 1 8 (98652091745646) true).map Grid.toRows)
def box17503_6_gram768_right : Option (Grid 11) := box17503_6_gram768_rightRows.map Grid.ofRows
theorem box17503_6_gram768_right_eq : splitChild? row17503Orientation.signs box17503_6_gram364_right 0 0 1 8 (98652091745646) true = box17503_6_gram768_right := by decide +kernel

theorem box17503_6_gram810_run : box17503_6_gram768_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram768_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram768_right

def box17503_6_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram768_right 0 0 1 10 (146347924167765) false).map Grid.toRows)
def box17503_6_gram810_left : Option (Grid 11) := box17503_6_gram810_leftRows.map Grid.ofRows
theorem box17503_6_gram810_left_eq : splitChild? row17503Orientation.signs box17503_6_gram768_right 0 0 1 10 (146347924167765) false = box17503_6_gram810_left := by decide +kernel

def box17503_6_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram768_right 0 0 1 10 (146347924167765) true).map Grid.toRows)
def box17503_6_gram810_right : Option (Grid 11) := box17503_6_gram810_rightRows.map Grid.ofRows
theorem box17503_6_gram810_right_eq : splitChild? row17503Orientation.signs box17503_6_gram768_right 0 0 1 10 (146347924167765) true = box17503_6_gram810_right := by decide +kernel

theorem box17503_6_gram811_run : box17503_6_gram810_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram810_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram810_left

def box17503_6_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram810_left 0 0 8 10 (-44590193718658) false).map Grid.toRows)
def box17503_6_gram811_left : Option (Grid 11) := box17503_6_gram811_leftRows.map Grid.ofRows
theorem box17503_6_gram811_left_eq : splitChild? row17503Orientation.signs box17503_6_gram810_left 0 0 8 10 (-44590193718658) false = box17503_6_gram811_left := by decide +kernel

def box17503_6_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram810_left 0 0 8 10 (-44590193718658) true).map Grid.toRows)
def box17503_6_gram811_right : Option (Grid 11) := box17503_6_gram811_rightRows.map Grid.ofRows
theorem box17503_6_gram811_right_eq : splitChild? row17503Orientation.signs box17503_6_gram810_left 0 0 8 10 (-44590193718658) true = box17503_6_gram811_right := by decide +kernel

theorem box17503_6_gram812_run : box17503_6_gram811_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram811_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram811_left

def box17503_6_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram811_left 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram812_left : Option (Grid 11) := box17503_6_gram812_leftRows.map Grid.ofRows
theorem box17503_6_gram812_left_eq : splitChild? row17503Orientation.signs box17503_6_gram811_left 0 0 1 8 (147939440568982) false = box17503_6_gram812_left := by decide +kernel

def box17503_6_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram811_left 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram812_right : Option (Grid 11) := box17503_6_gram812_rightRows.map Grid.ofRows
theorem box17503_6_gram812_right_eq : splitChild? row17503Orientation.signs box17503_6_gram811_left 0 0 1 8 (147939440568982) true = box17503_6_gram812_right := by decide +kernel

def box17503_6_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram812_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_6_gram856_run0 : Option (Grid 11) := box17503_6_gram856_run0Rows.map Grid.ofRows
theorem box17503_6_gram856_run0_eq : (box17503_6_gram812_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram856_run0 := by decide +kernel

theorem box17503_6_gram856_run : box17503_6_gram812_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram856_run0 :=
  box17503_6_gram856_run0_eq

def box17503_6_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram856_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
def box17503_6_gram856_left : Option (Grid 11) := box17503_6_gram856_leftRows.map Grid.ofRows
theorem box17503_6_gram856_left_eq : splitChild? row17503Orientation.signs box17503_6_gram856_run0 0 0 1 10 (120908491555488) false = box17503_6_gram856_left := by decide +kernel

def box17503_6_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram856_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
def box17503_6_gram856_right : Option (Grid 11) := box17503_6_gram856_rightRows.map Grid.ofRows
theorem box17503_6_gram856_right_eq : splitChild? row17503Orientation.signs box17503_6_gram856_run0 0 0 1 10 (120908491555488) true = box17503_6_gram856_right := by decide +kernel

theorem box17503_6_gram857_run : box17503_6_gram856_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram856_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram856_left

def box17503_6_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram856_left 0 0 8 10 (-70029626330935) false).map Grid.toRows)
def box17503_6_gram857_left : Option (Grid 11) := box17503_6_gram857_leftRows.map Grid.ofRows
theorem box17503_6_gram857_left_eq : splitChild? row17503Orientation.signs box17503_6_gram856_left 0 0 8 10 (-70029626330935) false = box17503_6_gram857_left := by decide +kernel

def box17503_6_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram856_left 0 0 8 10 (-70029626330935) true).map Grid.toRows)
def box17503_6_gram857_right : Option (Grid 11) := box17503_6_gram857_rightRows.map Grid.ofRows
theorem box17503_6_gram857_right_eq : splitChild? row17503Orientation.signs box17503_6_gram856_left 0 0 8 10 (-70029626330935) true = box17503_6_gram857_right := by decide +kernel

def box17503_6_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram856_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_6_gram906_run0 : Option (Grid 11) := box17503_6_gram906_run0Rows.map Grid.ofRows
theorem box17503_6_gram906_run0_eq : (box17503_6_gram856_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram906_run0 := by decide +kernel

theorem box17503_6_gram906_run : box17503_6_gram856_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram906_run0 :=
  box17503_6_gram906_run0_eq

def box17503_6_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
def box17503_6_gram906_left : Option (Grid 11) := box17503_6_gram906_leftRows.map Grid.ofRows
theorem box17503_6_gram906_left_eq : splitChild? row17503Orientation.signs box17503_6_gram906_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram906_left := by decide +kernel

def box17503_6_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
def box17503_6_gram906_right : Option (Grid 11) := box17503_6_gram906_rightRows.map Grid.ofRows
theorem box17503_6_gram906_right_eq : splitChild? row17503Orientation.signs box17503_6_gram906_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram906_right := by decide +kernel

theorem box17503_6_gram934_run : box17503_6_gram906_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram906_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram906_right

def box17503_6_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
def box17503_6_gram934_left : Option (Grid 11) := box17503_6_gram934_leftRows.map Grid.ofRows
theorem box17503_6_gram934_left_eq : splitChild? row17503Orientation.signs box17503_6_gram906_right 0 0 1 8 (172583114980650) false = box17503_6_gram934_left := by decide +kernel

def box17503_6_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram906_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
def box17503_6_gram934_right : Option (Grid 11) := box17503_6_gram934_rightRows.map Grid.ofRows
theorem box17503_6_gram934_right_eq : splitChild? row17503Orientation.signs box17503_6_gram906_right 0 0 1 8 (172583114980650) true = box17503_6_gram934_right := by decide +kernel

theorem box17503_6_gram971_run : box17503_6_gram811_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram811_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram811_right

def box17503_6_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram811_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram971_left : Option (Grid 11) := box17503_6_gram971_leftRows.map Grid.ofRows
theorem box17503_6_gram971_left_eq : splitChild? row17503Orientation.signs box17503_6_gram811_right 0 0 1 8 (147939440568982) false = box17503_6_gram971_left := by decide +kernel

def box17503_6_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram811_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram971_right : Option (Grid 11) := box17503_6_gram971_rightRows.map Grid.ofRows
theorem box17503_6_gram971_right_eq : splitChild? row17503Orientation.signs box17503_6_gram811_right 0 0 1 8 (147939440568982) true = box17503_6_gram971_right := by decide +kernel

def box17503_6_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram971_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_6_gram991_run0 : Option (Grid 11) := box17503_6_gram991_run0Rows.map Grid.ofRows
theorem box17503_6_gram991_run0_eq : (box17503_6_gram971_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram991_run0 := by decide +kernel

theorem box17503_6_gram991_run : box17503_6_gram971_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram991_run0 :=
  box17503_6_gram991_run0_eq

def box17503_6_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram991_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
def box17503_6_gram991_left : Option (Grid 11) := box17503_6_gram991_leftRows.map Grid.ofRows
theorem box17503_6_gram991_left_eq : splitChild? row17503Orientation.signs box17503_6_gram991_run0 0 0 1 10 (120908491555488) false = box17503_6_gram991_left := by decide +kernel

def box17503_6_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram991_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
def box17503_6_gram991_right : Option (Grid 11) := box17503_6_gram991_rightRows.map Grid.ofRows
theorem box17503_6_gram991_right_eq : splitChild? row17503Orientation.signs box17503_6_gram991_run0 0 0 1 10 (120908491555488) true = box17503_6_gram991_right := by decide +kernel

def box17503_6_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram991_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_6_gram1015_run0 : Option (Grid 11) := box17503_6_gram1015_run0Rows.map Grid.ofRows
theorem box17503_6_gram1015_run0_eq : (box17503_6_gram991_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_6_gram1015_run0 := by decide +kernel

theorem box17503_6_gram1015_run : box17503_6_gram991_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_6_gram1015_run0 :=
  box17503_6_gram1015_run0_eq

def box17503_6_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1015_run0 0 0 8 10 (-19150761106381) false).map Grid.toRows)
def box17503_6_gram1015_left : Option (Grid 11) := box17503_6_gram1015_leftRows.map Grid.ofRows
theorem box17503_6_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1015_run0 0 0 8 10 (-19150761106381) false = box17503_6_gram1015_left := by decide +kernel

def box17503_6_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1015_run0 0 0 8 10 (-19150761106381) true).map Grid.toRows)
def box17503_6_gram1015_right : Option (Grid 11) := box17503_6_gram1015_rightRows.map Grid.ofRows
theorem box17503_6_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1015_run0 0 0 8 10 (-19150761106381) true = box17503_6_gram1015_right := by decide +kernel

def box17503_6_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram810_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_6_gram1064_run0 : Option (Grid 11) := box17503_6_gram1064_run0Rows.map Grid.ofRows
theorem box17503_6_gram1064_run0_eq : (box17503_6_gram810_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram1064_run0 := by decide +kernel

theorem box17503_6_gram1064_run : box17503_6_gram810_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram1064_run0 :=
  box17503_6_gram1064_run0_eq

def box17503_6_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_run0 0 0 8 10 (-44590193718658) false).map Grid.toRows)
def box17503_6_gram1064_left : Option (Grid 11) := box17503_6_gram1064_leftRows.map Grid.ofRows
theorem box17503_6_gram1064_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_run0 0 0 8 10 (-44590193718658) false = box17503_6_gram1064_left := by decide +kernel

def box17503_6_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_run0 0 0 8 10 (-44590193718658) true).map Grid.toRows)
def box17503_6_gram1064_right : Option (Grid 11) := box17503_6_gram1064_rightRows.map Grid.ofRows
theorem box17503_6_gram1064_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_run0 0 0 8 10 (-44590193718658) true = box17503_6_gram1064_right := by decide +kernel

theorem box17503_6_gram1065_run : box17503_6_gram1064_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1064_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1064_left

def box17503_6_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_left 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram1065_left : Option (Grid 11) := box17503_6_gram1065_leftRows.map Grid.ofRows
theorem box17503_6_gram1065_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_left 0 0 1 8 (147939440568982) false = box17503_6_gram1065_left := by decide +kernel

def box17503_6_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_left 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram1065_right : Option (Grid 11) := box17503_6_gram1065_rightRows.map Grid.ofRows
theorem box17503_6_gram1065_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_left 0 0 1 8 (147939440568982) true = box17503_6_gram1065_right := by decide +kernel

theorem box17503_6_gram1066_run : box17503_6_gram1065_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1065_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1065_left

def box17503_6_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1065_left 0 0 1 10 (171787356780042) false).map Grid.toRows)
def box17503_6_gram1066_left : Option (Grid 11) := box17503_6_gram1066_leftRows.map Grid.ofRows
theorem box17503_6_gram1066_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1065_left 0 0 1 10 (171787356780042) false = box17503_6_gram1066_left := by decide +kernel

def box17503_6_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1065_left 0 0 1 10 (171787356780042) true).map Grid.toRows)
def box17503_6_gram1066_right : Option (Grid 11) := box17503_6_gram1066_rightRows.map Grid.ofRows
theorem box17503_6_gram1066_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1065_left 0 0 1 10 (171787356780042) true = box17503_6_gram1066_right := by decide +kernel

theorem box17503_6_gram1067_run : box17503_6_gram1066_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1066_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1066_left

def box17503_6_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1066_left 0 0 8 10 (-70029626330935) false).map Grid.toRows)
def box17503_6_gram1067_left : Option (Grid 11) := box17503_6_gram1067_leftRows.map Grid.ofRows
theorem box17503_6_gram1067_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1066_left 0 0 8 10 (-70029626330935) false = box17503_6_gram1067_left := by decide +kernel

def box17503_6_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1066_left 0 0 8 10 (-70029626330935) true).map Grid.toRows)
def box17503_6_gram1067_right : Option (Grid 11) := box17503_6_gram1067_rightRows.map Grid.ofRows
theorem box17503_6_gram1067_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1066_left 0 0 8 10 (-70029626330935) true = box17503_6_gram1067_right := by decide +kernel

def box17503_6_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1066_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_6_gram1112_run0 : Option (Grid 11) := box17503_6_gram1112_run0Rows.map Grid.ofRows
theorem box17503_6_gram1112_run0_eq : (box17503_6_gram1066_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram1112_run0 := by decide +kernel

theorem box17503_6_gram1112_run : box17503_6_gram1066_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram1112_run0 :=
  box17503_6_gram1112_run0_eq

def box17503_6_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
def box17503_6_gram1112_left : Option (Grid 11) := box17503_6_gram1112_leftRows.map Grid.ofRows
theorem box17503_6_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram1112_left := by decide +kernel

def box17503_6_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
def box17503_6_gram1112_right : Option (Grid 11) := box17503_6_gram1112_rightRows.map Grid.ofRows
theorem box17503_6_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram1112_right := by decide +kernel

def box17503_6_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1065_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_6_gram1157_run0 : Option (Grid 11) := box17503_6_gram1157_run0Rows.map Grid.ofRows
theorem box17503_6_gram1157_run0_eq : (box17503_6_gram1065_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram1157_run0 := by decide +kernel

theorem box17503_6_gram1157_run : box17503_6_gram1065_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram1157_run0 :=
  box17503_6_gram1157_run0_eq

def box17503_6_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1157_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
def box17503_6_gram1157_left : Option (Grid 11) := box17503_6_gram1157_leftRows.map Grid.ofRows
theorem box17503_6_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1157_run0 0 0 1 10 (171787356780042) false = box17503_6_gram1157_left := by decide +kernel

def box17503_6_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1157_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
def box17503_6_gram1157_right : Option (Grid 11) := box17503_6_gram1157_rightRows.map Grid.ofRows
theorem box17503_6_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1157_run0 0 0 1 10 (171787356780042) true = box17503_6_gram1157_right := by decide +kernel

theorem box17503_6_gram1158_run : box17503_6_gram1157_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1157_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1157_left

def box17503_6_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1157_left 0 0 8 10 (-70029626330935) false).map Grid.toRows)
def box17503_6_gram1158_left : Option (Grid 11) := box17503_6_gram1158_leftRows.map Grid.ofRows
theorem box17503_6_gram1158_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1157_left 0 0 8 10 (-70029626330935) false = box17503_6_gram1158_left := by decide +kernel

def box17503_6_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1157_left 0 0 8 10 (-70029626330935) true).map Grid.toRows)
def box17503_6_gram1158_right : Option (Grid 11) := box17503_6_gram1158_rightRows.map Grid.ofRows
theorem box17503_6_gram1158_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1157_left 0 0 8 10 (-70029626330935) true = box17503_6_gram1158_right := by decide +kernel

theorem box17503_6_gram1212_run : box17503_6_gram1064_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1064_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1064_right

def box17503_6_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
def box17503_6_gram1212_left : Option (Grid 11) := box17503_6_gram1212_leftRows.map Grid.ofRows
theorem box17503_6_gram1212_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_right 0 0 1 8 (147939440568982) false = box17503_6_gram1212_left := by decide +kernel

def box17503_6_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1064_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
def box17503_6_gram1212_right : Option (Grid 11) := box17503_6_gram1212_rightRows.map Grid.ofRows
theorem box17503_6_gram1212_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1064_right 0 0 1 8 (147939440568982) true = box17503_6_gram1212_right := by decide +kernel

theorem box17503_6_gram1213_run : box17503_6_gram1212_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1212_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1212_left

def box17503_6_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1212_left 0 0 1 10 (171787356780042) false).map Grid.toRows)
def box17503_6_gram1213_left : Option (Grid 11) := box17503_6_gram1213_leftRows.map Grid.ofRows
theorem box17503_6_gram1213_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1212_left 0 0 1 10 (171787356780042) false = box17503_6_gram1213_left := by decide +kernel

def box17503_6_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1212_left 0 0 1 10 (171787356780042) true).map Grid.toRows)
def box17503_6_gram1213_right : Option (Grid 11) := box17503_6_gram1213_rightRows.map Grid.ofRows
theorem box17503_6_gram1213_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1212_left 0 0 1 10 (171787356780042) true = box17503_6_gram1213_right := by decide +kernel

theorem box17503_6_gram1264_run : box17503_6_gram1212_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1212_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1212_right

def box17503_6_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1212_right 0 0 1 10 (171787356780042) false).map Grid.toRows)
def box17503_6_gram1264_left : Option (Grid 11) := box17503_6_gram1264_leftRows.map Grid.ofRows
theorem box17503_6_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1212_right 0 0 1 10 (171787356780042) false = box17503_6_gram1264_left := by decide +kernel

def box17503_6_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1212_right 0 0 1 10 (171787356780042) true).map Grid.toRows)
def box17503_6_gram1264_right : Option (Grid 11) := box17503_6_gram1264_rightRows.map Grid.ofRows
theorem box17503_6_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1212_right 0 0 1 10 (171787356780042) true = box17503_6_gram1264_right := by decide +kernel

theorem box17503_6_gram1265_run : box17503_6_gram1264_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1264_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1264_left

def box17503_6_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1264_left 0 0 8 10 (-19150761106381) false).map Grid.toRows)
def box17503_6_gram1265_left : Option (Grid 11) := box17503_6_gram1265_leftRows.map Grid.ofRows
theorem box17503_6_gram1265_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1264_left 0 0 8 10 (-19150761106381) false = box17503_6_gram1265_left := by decide +kernel

def box17503_6_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1264_left 0 0 8 10 (-19150761106381) true).map Grid.toRows)
def box17503_6_gram1265_right : Option (Grid 11) := box17503_6_gram1265_rightRows.map Grid.ofRows
theorem box17503_6_gram1265_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1264_left 0 0 8 10 (-19150761106381) true = box17503_6_gram1265_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
