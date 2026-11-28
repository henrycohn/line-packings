module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram88_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_12_gram89_run0 : Option (Grid 12) := box12133_12_gram89_run0Rows.map Grid.ofRows
private theorem box12133_12_gram89_run0_eq : (box12133_12_gram88_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_12_gram89_run0 := by decide +kernel

private theorem box12133_12_gram89_run : box12133_12_gram88_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_12_gram89_run0 :=
  box12133_12_gram89_run0_eq

private def box12133_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram89_run0 0 0 1 10 (49338460039980) false).map Grid.toRows)
private def box12133_12_gram89_left : Option (Grid 12) := box12133_12_gram89_leftRows.map Grid.ofRows
private theorem box12133_12_gram89_left_eq : splitChild? row12133Orientation.signs box12133_12_gram89_run0 0 0 1 10 (49338460039980) false = box12133_12_gram89_left := by decide +kernel

private def box12133_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram89_run0 0 0 1 10 (49338460039980) true).map Grid.toRows)
private def box12133_12_gram89_right : Option (Grid 12) := box12133_12_gram89_rightRows.map Grid.ofRows
private theorem box12133_12_gram89_right_eq : splitChild? row12133Orientation.signs box12133_12_gram89_run0 0 0 1 10 (49338460039980) true = box12133_12_gram89_right := by decide +kernel

private def box12133_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram89_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_12_gram90_run0 : Option (Grid 12) := box12133_12_gram90_run0Rows.map Grid.ofRows
private theorem box12133_12_gram90_run0_eq : (box12133_12_gram89_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_12_gram90_run0 := by decide +kernel

private theorem box12133_12_gram90_run : box12133_12_gram89_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_12_gram90_run0 :=
  box12133_12_gram90_run0_eq

private def box12133_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram90_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram90_left : Option (Grid 12) := box12133_12_gram90_leftRows.map Grid.ofRows
private theorem box12133_12_gram90_left_eq : splitChild? row12133Orientation.signs box12133_12_gram90_run0 0 0 1 8 (141863825270063) false = box12133_12_gram90_left := by decide +kernel

private def box12133_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram90_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram90_right : Option (Grid 12) := box12133_12_gram90_rightRows.map Grid.ofRows
private theorem box12133_12_gram90_right_eq : splitChild? row12133Orientation.signs box12133_12_gram90_run0 0 0 1 8 (141863825270063) true = box12133_12_gram90_right := by decide +kernel

private def box12133_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram90_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031))).map Grid.toRows)
private def box12133_12_gram91_run0 : Option (Grid 12) := box12133_12_gram91_run0Rows.map Grid.ofRows
private theorem box12133_12_gram91_run0_eq : (box12133_12_gram90_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031)) = box12133_12_gram91_run0 := by decide +kernel

private theorem box12133_12_gram91_run : box12133_12_gram90_left.bind (run row12133Orientation.signs 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031) = box12133_12_gram91_run0 :=
  box12133_12_gram91_run0_eq

private def box12133_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram91_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram91_left : Option (Grid 12) := box12133_12_gram91_leftRows.map Grid.ofRows
private theorem box12133_12_gram91_left_eq : splitChild? row12133Orientation.signs box12133_12_gram91_run0 0 0 4 8 (45519169368483) false = box12133_12_gram91_left := by decide +kernel

private def box12133_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram91_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram91_right : Option (Grid 12) := box12133_12_gram91_rightRows.map Grid.ofRows
private theorem box12133_12_gram91_right_eq : splitChild? row12133Orientation.signs box12133_12_gram91_run0 0 0 4 8 (45519169368483) true = box12133_12_gram91_right := by decide +kernel

private def box12133_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_12_gram92_run0 : Option (Grid 12) := box12133_12_gram92_run0Rows.map Grid.ofRows
private theorem box12133_12_gram92_run0_eq : (box12133_12_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081)) = box12133_12_gram92_run0 := by decide +kernel

private theorem box12133_12_gram92_run : box12133_12_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081) = box12133_12_gram92_run0 :=
  box12133_12_gram92_run0_eq

private def box12133_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram92_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram92_left : Option (Grid 12) := box12133_12_gram92_leftRows.map Grid.ofRows
private theorem box12133_12_gram92_left_eq : splitChild? row12133Orientation.signs box12133_12_gram92_run0 0 0 1 10 (37963310762219) false = box12133_12_gram92_left := by decide +kernel

private def box12133_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram92_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram92_right : Option (Grid 12) := box12133_12_gram92_rightRows.map Grid.ofRows
private theorem box12133_12_gram92_right_eq : splitChild? row12133Orientation.signs box12133_12_gram92_run0 0 0 1 10 (37963310762219) true = box12133_12_gram92_right := by decide +kernel

private def box12133_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram92_left.bind (run row12133Orientation.signs 32 0xb062b2a1a27121a02130a285607270a1a871a27182403240421072b687b3a073a3b1b7a1b2a1ba71a271213072b6a28570b3b7a1ba81a871b23182403240421087b3b7a1ba81ba41a841a0412130))).map Grid.toRows)
private def box12133_12_gram93_run0 : Option (Grid 12) := box12133_12_gram93_run0Rows.map Grid.ofRows
private theorem box12133_12_gram93_run0_eq : (box12133_12_gram92_left.bind (run row12133Orientation.signs 32 0xb062b2a1a27121a02130a285607270a1a871a27182403240421072b687b3a073a3b1b7a1b2a1ba71a271213072b6a28570b3b7a1ba81a871b23182403240421087b3b7a1ba81ba41a841a0412130)) = box12133_12_gram93_run0 := by decide +kernel

private def box12133_12_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram93_run0.bind (run row12133Orientation.signs 7 0xb062b2a1a27121a02130a2856072))).map Grid.toRows)
private def box12133_12_gram93_run32 : Option (Grid 12) := box12133_12_gram93_run32Rows.map Grid.ofRows
private theorem box12133_12_gram93_run32_eq : (box12133_12_gram93_run0.bind (run row12133Orientation.signs 7 0xb062b2a1a27121a02130a2856072)) = box12133_12_gram93_run32 := by decide +kernel

private theorem box12133_12_gram93_run : box12133_12_gram92_left.bind (run row12133Orientation.signs 39 0xb062b2a1a27121a02130a285607270a1a871a27182403240421072b687b3a073a3b1b7a1b2a1ba71a271213072b6a28570b3b7a1ba81a871b23182403240421087b3b7a1ba81ba41a841a0412130) = box12133_12_gram93_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb062b2a1a27121a02130a285607270a1a871a27182403240421072b687b3a073a3b1b7a1b2a1ba71a271213072b6a28570b3b7a1ba81a871b23182403240421087b3b7a1ba81ba41a841a0412130 box12133_12_gram93_run0_eq (box12133_12_gram93_run32_eq)

def box12133_12_gram93 : Tree 12 := .close 39 0xb062b2a1a27121a02130a285607270a1a871a27182403240421072b687b3a073a3b1b7a1b2a1ba71a271213072b6a28570b3b7a1ba81a871b23182403240421087b3b7a1ba81ba41a841a0412130
private theorem box12133_12_gram93_checked : box12133_12_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram93_run (by decide +kernel)

private theorem box12133_12_gram94_run : box12133_12_gram92_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram92_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram92_right

private def box12133_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram92_right 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram94_left : Option (Grid 12) := box12133_12_gram94_leftRows.map Grid.ofRows
private theorem box12133_12_gram94_left_eq : splitChild? row12133Orientation.signs box12133_12_gram92_right 0 0 1 8 (130742704493633) false = box12133_12_gram94_left := by decide +kernel

private def box12133_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram92_right 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram94_right : Option (Grid 12) := box12133_12_gram94_rightRows.map Grid.ofRows
private theorem box12133_12_gram94_right_eq : splitChild? row12133Orientation.signs box12133_12_gram92_right 0 0 1 8 (130742704493633) true = box12133_12_gram94_right := by decide +kernel

private def box12133_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram94_left.bind (run row12133Orientation.signs 12 0xb0626032b231324021404210b09842b34381908140818031))).map Grid.toRows)
private def box12133_12_gram95_run0 : Option (Grid 12) := box12133_12_gram95_run0Rows.map Grid.ofRows
private theorem box12133_12_gram95_run0_eq : (box12133_12_gram94_left.bind (run row12133Orientation.signs 12 0xb0626032b231324021404210b09842b34381908140818031)) = box12133_12_gram95_run0 := by decide +kernel

private theorem box12133_12_gram95_run : box12133_12_gram94_left.bind (run row12133Orientation.signs 12 0xb0626032b231324021404210b09842b34381908140818031) = box12133_12_gram95_run0 :=
  box12133_12_gram95_run0_eq

def box12133_12_gram95 : Tree 12 := .close 12 0xb0626032b231324021404210b09842b34381908140818031
private theorem box12133_12_gram95_checked : box12133_12_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram95_run (by decide +kernel)

private def box12133_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram94_right.bind (run row12133Orientation.signs 18 0x80b990b8b0626032b23132404210b398b198918442b3b481938143819081408180312130))).map Grid.toRows)
private def box12133_12_gram96_run0 : Option (Grid 12) := box12133_12_gram96_run0Rows.map Grid.ofRows
private theorem box12133_12_gram96_run0_eq : (box12133_12_gram94_right.bind (run row12133Orientation.signs 18 0x80b990b8b0626032b23132404210b398b198918442b3b481938143819081408180312130)) = box12133_12_gram96_run0 := by decide +kernel

private theorem box12133_12_gram96_run : box12133_12_gram94_right.bind (run row12133Orientation.signs 18 0x80b990b8b0626032b23132404210b398b198918442b3b481938143819081408180312130) = box12133_12_gram96_run0 :=
  box12133_12_gram96_run0_eq

def box12133_12_gram96 : Tree 12 := .close 18 0x80b990b8b0626032b23132404210b398b198918442b3b481938143819081408180312130
private theorem box12133_12_gram96_checked : box12133_12_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram96_run (by decide +kernel)

def box12133_12_gram94 : Tree 12 := .split 0 0x0 1 8 (130742704493633) box12133_12_gram95 box12133_12_gram96
private theorem box12133_12_gram94_checked : box12133_12_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram94_run box12133_12_gram94_left_eq box12133_12_gram94_right_eq box12133_12_gram95_checked box12133_12_gram96_checked

def box12133_12_gram92 : Tree 12 := .split 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081 1 10 (37963310762219) box12133_12_gram93 box12133_12_gram94
private theorem box12133_12_gram92_checked : box12133_12_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram92_run box12133_12_gram92_left_eq box12133_12_gram92_right_eq box12133_12_gram93_checked box12133_12_gram94_checked

private def box12133_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram91_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_12_gram97_run0 : Option (Grid 12) := box12133_12_gram97_run0Rows.map Grid.ofRows
private theorem box12133_12_gram97_run0_eq : (box12133_12_gram91_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130)) = box12133_12_gram97_run0 := by decide +kernel

private theorem box12133_12_gram97_run : box12133_12_gram91_right.bind (run row12133Orientation.signs 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130) = box12133_12_gram97_run0 :=
  box12133_12_gram97_run0_eq

def box12133_12_gram97 : Tree 12 := .close 20 0x103232b121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_12_gram97_checked : box12133_12_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram91_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram97_run (by decide +kernel)

def box12133_12_gram91 : Tree 12 := .split 25 0x3240421021303240421021303240421021303240421021303240421021309081903132404210938493814381408187318031 4 8 (45519169368483) box12133_12_gram92 box12133_12_gram97
private theorem box12133_12_gram91_checked : box12133_12_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram91_run box12133_12_gram91_left_eq box12133_12_gram91_right_eq box12133_12_gram92_checked box12133_12_gram97_checked

private def box12133_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram90_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_12_gram98_run0 : Option (Grid 12) := box12133_12_gram98_run0Rows.map Grid.ofRows
private theorem box12133_12_gram98_run0_eq : (box12133_12_gram90_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_12_gram98_run0 := by decide +kernel

private theorem box12133_12_gram98_run : box12133_12_gram90_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_12_gram98_run0 :=
  box12133_12_gram98_run0_eq

private def box12133_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram98_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram98_left : Option (Grid 12) := box12133_12_gram98_leftRows.map Grid.ofRows
private theorem box12133_12_gram98_left_eq : splitChild? row12133Orientation.signs box12133_12_gram98_run0 0 0 4 8 (45519169368483) false = box12133_12_gram98_left := by decide +kernel

private def box12133_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram98_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram98_right : Option (Grid 12) := box12133_12_gram98_rightRows.map Grid.ofRows
private theorem box12133_12_gram98_right_eq : splitChild? row12133Orientation.signs box12133_12_gram98_run0 0 0 4 8 (45519169368483) true = box12133_12_gram98_right := by decide +kernel

private def box12133_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram98_left.bind (run row12133Orientation.signs 3 0xb498b1989184))).map Grid.toRows)
private def box12133_12_gram99_run0 : Option (Grid 12) := box12133_12_gram99_run0Rows.map Grid.ofRows
private theorem box12133_12_gram99_run0_eq : (box12133_12_gram98_left.bind (run row12133Orientation.signs 3 0xb498b1989184)) = box12133_12_gram99_run0 := by decide +kernel

private theorem box12133_12_gram99_run : box12133_12_gram98_left.bind (run row12133Orientation.signs 3 0xb498b1989184) = box12133_12_gram99_run0 :=
  box12133_12_gram99_run0_eq

private def box12133_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram99_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram99_left : Option (Grid 12) := box12133_12_gram99_leftRows.map Grid.ofRows
private theorem box12133_12_gram99_left_eq : splitChild? row12133Orientation.signs box12133_12_gram99_run0 0 0 1 10 (37963310762219) false = box12133_12_gram99_left := by decide +kernel

private def box12133_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram99_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram99_right : Option (Grid 12) := box12133_12_gram99_rightRows.map Grid.ofRows
private theorem box12133_12_gram99_right_eq : splitChild? row12133Orientation.signs box12133_12_gram99_run0 0 0 1 10 (37963310762219) true = box12133_12_gram99_right := by decide +kernel

private def box12133_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_12_gram100_run0 : Option (Grid 12) := box12133_12_gram100_run0Rows.map Grid.ofRows
private theorem box12133_12_gram100_run0_eq : (box12133_12_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_12_gram100_run0 := by decide +kernel

private theorem box12133_12_gram100_run : box12133_12_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_12_gram100_run0 :=
  box12133_12_gram100_run0_eq

private def box12133_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram100_run0 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram100_left : Option (Grid 12) := box12133_12_gram100_leftRows.map Grid.ofRows
private theorem box12133_12_gram100_left_eq : splitChild? row12133Orientation.signs box12133_12_gram100_run0 0 0 1 8 (152984946046492) false = box12133_12_gram100_left := by decide +kernel

private def box12133_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram100_run0 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram100_right : Option (Grid 12) := box12133_12_gram100_rightRows.map Grid.ofRows
private theorem box12133_12_gram100_right_eq : splitChild? row12133Orientation.signs box12133_12_gram100_run0 0 0 1 8 (152984946046492) true = box12133_12_gram100_right := by decide +kernel

private def box12133_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram100_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3321021b772b6b7a1ba71ba41b731b23132404210b398b19893849381438140818031))).map Grid.toRows)
private def box12133_12_gram101_run0 : Option (Grid 12) := box12133_12_gram101_run0Rows.map Grid.ofRows
private theorem box12133_12_gram101_run0_eq : (box12133_12_gram100_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3321021b772b6b7a1ba71ba41b731b23132404210b398b19893849381438140818031)) = box12133_12_gram101_run0 := by decide +kernel

private theorem box12133_12_gram101_run : box12133_12_gram100_left.bind (run row12133Orientation.signs 21 0xb3212130321021b3321021b772b6b7a1ba71ba41b731b23132404210b398b19893849381438140818031) = box12133_12_gram101_run0 :=
  box12133_12_gram101_run0_eq

def box12133_12_gram101 : Tree 12 := .close 21 0xb3212130321021b3321021b772b6b7a1ba71ba41b731b23132404210b398b19893849381438140818031
private theorem box12133_12_gram101_checked : box12133_12_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram101_run (by decide +kernel)

private def box12133_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram100_right.bind (run row12133Orientation.signs 32 0x931090b8b062b23132402130421060723240213072b642b370b3b23132404210b398b098b7a19381ba71ba41b73190314031b19893849184b4819381438140818031))).map Grid.toRows)
private def box12133_12_gram102_run0 : Option (Grid 12) := box12133_12_gram102_run0Rows.map Grid.ofRows
private theorem box12133_12_gram102_run0_eq : (box12133_12_gram100_right.bind (run row12133Orientation.signs 32 0x931090b8b062b23132402130421060723240213072b642b370b3b23132404210b398b098b7a19381ba71ba41b73190314031b19893849184b4819381438140818031)) = box12133_12_gram102_run0 := by decide +kernel

private def box12133_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram102_run0.bind (run row12133Orientation.signs 1 0x9310))).map Grid.toRows)
private def box12133_12_gram102_run32 : Option (Grid 12) := box12133_12_gram102_run32Rows.map Grid.ofRows
private theorem box12133_12_gram102_run32_eq : (box12133_12_gram102_run0.bind (run row12133Orientation.signs 1 0x9310)) = box12133_12_gram102_run32 := by decide +kernel

private theorem box12133_12_gram102_run : box12133_12_gram100_right.bind (run row12133Orientation.signs 33 0x931090b8b062b23132402130421060723240213072b642b370b3b23132404210b398b098b7a19381ba71ba41b73190314031b19893849184b4819381438140818031) = box12133_12_gram102_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x931090b8b062b23132402130421060723240213072b642b370b3b23132404210b398b098b7a19381ba71ba41b73190314031b19893849184b4819381438140818031 box12133_12_gram102_run0_eq (box12133_12_gram102_run32_eq)

def box12133_12_gram102 : Tree 12 := .close 33 0x931090b8b062b23132402130421060723240213072b642b370b3b23132404210b398b098b7a19381ba71ba41b73190314031b19893849184b4819381438140818031
private theorem box12133_12_gram102_checked : box12133_12_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram102_run (by decide +kernel)

def box12133_12_gram100 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (152984946046492) box12133_12_gram101 box12133_12_gram102
private theorem box12133_12_gram100_checked : box12133_12_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram100_run box12133_12_gram100_left_eq box12133_12_gram100_right_eq box12133_12_gram101_checked box12133_12_gram102_checked

private theorem box12133_12_gram103_run : box12133_12_gram99_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram99_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram99_right

private def box12133_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram99_right 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram103_left : Option (Grid 12) := box12133_12_gram103_leftRows.map Grid.ofRows
private theorem box12133_12_gram103_left_eq : splitChild? row12133Orientation.signs box12133_12_gram99_right 0 0 1 8 (152984946046492) false = box12133_12_gram103_left := by decide +kernel

private def box12133_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram99_right 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram103_right : Option (Grid 12) := box12133_12_gram103_rightRows.map Grid.ofRows
private theorem box12133_12_gram103_right_eq : splitChild? row12133Orientation.signs box12133_12_gram99_right 0 0 1 8 (152984946046492) true = box12133_12_gram103_right := by decide +kernel

private def box12133_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031))).map Grid.toRows)
private def box12133_12_gram104_run0 : Option (Grid 12) := box12133_12_gram104_run0Rows.map Grid.ofRows
private theorem box12133_12_gram104_run0_eq : (box12133_12_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031)) = box12133_12_gram104_run0 := by decide +kernel

private theorem box12133_12_gram104_run : box12133_12_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031) = box12133_12_gram104_run0 :=
  box12133_12_gram104_run0_eq

def box12133_12_gram104 : Tree 12 := .close 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031
private theorem box12133_12_gram104_checked : box12133_12_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram104_run (by decide +kernel)

private def box12133_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram103_right.bind (run row12133Orientation.signs 32 0xb32121303210217572b65183b7a175a1b2a1ba51a251b58051a95398b098ba8551839381ba71a941b7319031b580538051b85398b19891849084b043ba81938143814081a8418031))).map Grid.toRows)
private def box12133_12_gram105_run0 : Option (Grid 12) := box12133_12_gram105_run0Rows.map Grid.ofRows
private theorem box12133_12_gram105_run0_eq : (box12133_12_gram103_right.bind (run row12133Orientation.signs 32 0xb32121303210217572b65183b7a175a1b2a1ba51a251b58051a95398b098ba8551839381ba71a941b7319031b580538051b85398b19891849084b043ba81938143814081a8418031)) = box12133_12_gram105_run0 := by decide +kernel

private def box12133_12_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram105_run0.bind (run row12133Orientation.signs 4 0xb321213032102175))).map Grid.toRows)
private def box12133_12_gram105_run32 : Option (Grid 12) := box12133_12_gram105_run32Rows.map Grid.ofRows
private theorem box12133_12_gram105_run32_eq : (box12133_12_gram105_run0.bind (run row12133Orientation.signs 4 0xb321213032102175)) = box12133_12_gram105_run32 := by decide +kernel

private theorem box12133_12_gram105_run : box12133_12_gram103_right.bind (run row12133Orientation.signs 36 0xb32121303210217572b65183b7a175a1b2a1ba51a251b58051a95398b098ba8551839381ba71a941b7319031b580538051b85398b19891849084b043ba81938143814081a8418031) = box12133_12_gram105_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb32121303210217572b65183b7a175a1b2a1ba51a251b58051a95398b098ba8551839381ba71a941b7319031b580538051b85398b19891849084b043ba81938143814081a8418031 box12133_12_gram105_run0_eq (box12133_12_gram105_run32_eq)

def box12133_12_gram105 : Tree 12 := .close 36 0xb32121303210217572b65183b7a175a1b2a1ba51a251b58051a95398b098ba8551839381ba71a941b7319031b580538051b85398b19891849084b043ba81938143814081a8418031
private theorem box12133_12_gram105_checked : box12133_12_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram103_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram105_run (by decide +kernel)

def box12133_12_gram103 : Tree 12 := .split 0 0x0 1 8 (152984946046492) box12133_12_gram104 box12133_12_gram105
private theorem box12133_12_gram103_checked : box12133_12_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram103_run box12133_12_gram103_left_eq box12133_12_gram103_right_eq box12133_12_gram104_checked box12133_12_gram105_checked

def box12133_12_gram99 : Tree 12 := .split 3 0xb498b1989184 1 10 (37963310762219) box12133_12_gram100 box12133_12_gram103
private theorem box12133_12_gram99_checked : box12133_12_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram99_run box12133_12_gram99_left_eq box12133_12_gram99_right_eq box12133_12_gram100_checked box12133_12_gram103_checked

private def box12133_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram98_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081))).map Grid.toRows)
private def box12133_12_gram106_run0 : Option (Grid 12) := box12133_12_gram106_run0Rows.map Grid.ofRows
private theorem box12133_12_gram106_run0_eq : (box12133_12_gram98_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081)) = box12133_12_gram106_run0 := by decide +kernel

private theorem box12133_12_gram106_run : box12133_12_gram98_right.bind (run row12133Orientation.signs 12 0x54b887b3b580b384b184b084b4985398b198938443814081) = box12133_12_gram106_run0 :=
  box12133_12_gram106_run0_eq

private def box12133_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram106_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram106_left : Option (Grid 12) := box12133_12_gram106_leftRows.map Grid.ofRows
private theorem box12133_12_gram106_left_eq : splitChild? row12133Orientation.signs box12133_12_gram106_run0 0 0 1 10 (37963310762219) false = box12133_12_gram106_left := by decide +kernel

private def box12133_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram106_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram106_right : Option (Grid 12) := box12133_12_gram106_rightRows.map Grid.ofRows
private theorem box12133_12_gram106_right_eq : splitChild? row12133Orientation.signs box12133_12_gram106_run0 0 0 1 10 (37963310762219) true = box12133_12_gram106_right := by decide +kernel

private def box12133_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram106_left.bind (run row12133Orientation.signs 15 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841))).map Grid.toRows)
private def box12133_12_gram107_run0 : Option (Grid 12) := box12133_12_gram107_run0Rows.map Grid.ofRows
private theorem box12133_12_gram107_run0_eq : (box12133_12_gram106_left.bind (run row12133Orientation.signs 15 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841)) = box12133_12_gram107_run0 := by decide +kernel

private theorem box12133_12_gram107_run : box12133_12_gram106_left.bind (run row12133Orientation.signs 15 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841) = box12133_12_gram107_run0 :=
  box12133_12_gram107_run0_eq

private def box12133_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram107_run0 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram107_left : Option (Grid 12) := box12133_12_gram107_leftRows.map Grid.ofRows
private theorem box12133_12_gram107_left_eq : splitChild? row12133Orientation.signs box12133_12_gram107_run0 0 0 1 8 (152984946046492) false = box12133_12_gram107_left := by decide +kernel

private def box12133_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram107_run0 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram107_right : Option (Grid 12) := box12133_12_gram107_rightRows.map Grid.ofRows
private theorem box12133_12_gram107_right_eq : splitChild? row12133Orientation.signs box12133_12_gram107_run0 0 0 1 8 (152984946046492) true = box12133_12_gram107_right := by decide +kernel

private def box12133_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram107_left.bind (run row12133Orientation.signs 29 0xb062603232b1b231b18032402140b130213040b8b07642b370b360b3b7a1ba71b73132404210b198ba85b3849184b08443814081a871a8418031))).map Grid.toRows)
private def box12133_12_gram108_run0 : Option (Grid 12) := box12133_12_gram108_run0Rows.map Grid.ofRows
private theorem box12133_12_gram108_run0_eq : (box12133_12_gram107_left.bind (run row12133Orientation.signs 29 0xb062603232b1b231b18032402140b130213040b8b07642b370b360b3b7a1ba71b73132404210b198ba85b3849184b08443814081a871a8418031)) = box12133_12_gram108_run0 := by decide +kernel

private theorem box12133_12_gram108_run : box12133_12_gram107_left.bind (run row12133Orientation.signs 29 0xb062603232b1b231b18032402140b130213040b8b07642b370b360b3b7a1ba71b73132404210b198ba85b3849184b08443814081a871a8418031) = box12133_12_gram108_run0 :=
  box12133_12_gram108_run0_eq

def box12133_12_gram108 : Tree 12 := .close 29 0xb062603232b1b231b18032402140b130213040b8b07642b370b360b3b7a1ba71b73132404210b198ba85b3849184b08443814081a871a8418031
private theorem box12133_12_gram108_checked : box12133_12_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram108_run (by decide +kernel)

private def box12133_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram107_right.bind (run row12133Orientation.signs 18 0xb3212130321021b33240213042103240213042b332404210b198b384b184438140818031))).map Grid.toRows)
private def box12133_12_gram109_run0 : Option (Grid 12) := box12133_12_gram109_run0Rows.map Grid.ofRows
private theorem box12133_12_gram109_run0_eq : (box12133_12_gram107_right.bind (run row12133Orientation.signs 18 0xb3212130321021b33240213042103240213042b332404210b198b384b184438140818031)) = box12133_12_gram109_run0 := by decide +kernel

private theorem box12133_12_gram109_run : box12133_12_gram107_right.bind (run row12133Orientation.signs 18 0xb3212130321021b33240213042103240213042b332404210b198b384b184438140818031) = box12133_12_gram109_run0 :=
  box12133_12_gram109_run0_eq

def box12133_12_gram109 : Tree 12 := .close 18 0xb3212130321021b33240213042103240213042b332404210b198b384b184438140818031
private theorem box12133_12_gram109_checked : box12133_12_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram107_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram109_run (by decide +kernel)

def box12133_12_gram107 : Tree 12 := .split 15 0x87b3b7a1ba85a87187b3b7a1ba85a87187b3b7a1ba8442a1a871ba41a841 1 8 (152984946046492) box12133_12_gram108 box12133_12_gram109
private theorem box12133_12_gram107_checked : box12133_12_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram107_run box12133_12_gram107_left_eq box12133_12_gram107_right_eq box12133_12_gram108_checked box12133_12_gram109_checked

private def box12133_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_12_gram110_run0 : Option (Grid 12) := box12133_12_gram110_run0Rows.map Grid.ofRows
private theorem box12133_12_gram110_run0_eq : (box12133_12_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_12_gram110_run0 := by decide +kernel

private theorem box12133_12_gram110_run : box12133_12_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_12_gram110_run0 :=
  box12133_12_gram110_run0_eq

private def box12133_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram110_run0 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram110_left : Option (Grid 12) := box12133_12_gram110_leftRows.map Grid.ofRows
private theorem box12133_12_gram110_left_eq : splitChild? row12133Orientation.signs box12133_12_gram110_run0 0 0 1 8 (152984946046492) false = box12133_12_gram110_left := by decide +kernel

private def box12133_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram110_run0 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram110_right : Option (Grid 12) := box12133_12_gram110_rightRows.map Grid.ofRows
private theorem box12133_12_gram110_right_eq : splitChild? row12133Orientation.signs box12133_12_gram110_run0 0 0 1 8 (152984946046492) true = box12133_12_gram110_right := by decide +kernel

private def box12133_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram110_left.bind (run row12133Orientation.signs 21 0x21b0b180b1302130321021b3b062b23132402140213042b360b332404210b384b184b084438140818031))).map Grid.toRows)
private def box12133_12_gram111_run0 : Option (Grid 12) := box12133_12_gram111_run0Rows.map Grid.ofRows
private theorem box12133_12_gram111_run0_eq : (box12133_12_gram110_left.bind (run row12133Orientation.signs 21 0x21b0b180b1302130321021b3b062b23132402140213042b360b332404210b384b184b084438140818031)) = box12133_12_gram111_run0 := by decide +kernel

private theorem box12133_12_gram111_run : box12133_12_gram110_left.bind (run row12133Orientation.signs 21 0x21b0b180b1302130321021b3b062b23132402140213042b360b332404210b384b184b084438140818031) = box12133_12_gram111_run0 :=
  box12133_12_gram111_run0_eq

def box12133_12_gram111 : Tree 12 := .close 21 0x21b0b180b1302130321021b3b062b23132402140213042b360b332404210b384b184b084438140818031
private theorem box12133_12_gram111_checked : box12133_12_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram110_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram111_run (by decide +kernel)

private def box12133_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram110_right.bind (run row12133Orientation.signs 32 0xb32121303210217551a475a172a1a2512140213054b872b651a442b3b7a1b5a1b2313240213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031))).map Grid.toRows)
private def box12133_12_gram112_run0 : Option (Grid 12) := box12133_12_gram112_run0Rows.map Grid.ofRows
private theorem box12133_12_gram112_run0_eq : (box12133_12_gram110_right.bind (run row12133Orientation.signs 32 0xb32121303210217551a475a172a1a2512140213054b872b651a442b3b7a1b5a1b2313240213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031)) = box12133_12_gram112_run0 := by decide +kernel

private def box12133_12_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram112_run0.bind (run row12133Orientation.signs 8 0xb32121303210217551a475a172a1a251))).map Grid.toRows)
private def box12133_12_gram112_run32 : Option (Grid 12) := box12133_12_gram112_run32Rows.map Grid.ofRows
private theorem box12133_12_gram112_run32_eq : (box12133_12_gram112_run0.bind (run row12133Orientation.signs 8 0xb32121303210217551a475a172a1a251)) = box12133_12_gram112_run32 := by decide +kernel

private theorem box12133_12_gram112_run : box12133_12_gram110_right.bind (run row12133Orientation.signs 40 0xb32121303210217551a475a172a1a2512140213054b872b651a442b3b7a1b5a1b2313240213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031) = box12133_12_gram112_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb32121303210217551a475a172a1a2512140213054b872b651a442b3b7a1b5a1b2313240213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031 box12133_12_gram112_run0_eq (box12133_12_gram112_run32_eq)

def box12133_12_gram112 : Tree 12 := .close 40 0xb32121303210217551a475a172a1a2512140213054b872b651a442b3b7a1b5a1b2313240213054b8ba8542b35183b5a1ba71b731324042105398b198ba85ba84b38493849184518343814081a8418031
private theorem box12133_12_gram112_checked : box12133_12_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram112_run (by decide +kernel)

def box12133_12_gram110 : Tree 12 := .split 2 0x51a442a1 1 8 (152984946046492) box12133_12_gram111 box12133_12_gram112
private theorem box12133_12_gram110_checked : box12133_12_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram110_run box12133_12_gram110_left_eq box12133_12_gram110_right_eq box12133_12_gram111_checked box12133_12_gram112_checked

def box12133_12_gram106 : Tree 12 := .split 12 0x54b887b3b580b384b184b084b4985398b198938443814081 1 10 (37963310762219) box12133_12_gram107 box12133_12_gram110
private theorem box12133_12_gram106_checked : box12133_12_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram106_run box12133_12_gram106_left_eq box12133_12_gram106_right_eq box12133_12_gram107_checked box12133_12_gram110_checked

def box12133_12_gram98 : Tree 12 := .split 1 0x8031 4 8 (45519169368483) box12133_12_gram99 box12133_12_gram106
private theorem box12133_12_gram98_checked : box12133_12_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram98_run box12133_12_gram98_left_eq box12133_12_gram98_right_eq box12133_12_gram99_checked box12133_12_gram106_checked

def box12133_12_gram90 : Tree 12 := .split 1 0x42a1 1 8 (141863825270063) box12133_12_gram91 box12133_12_gram98
private theorem box12133_12_gram90_checked : box12133_12_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram90_run box12133_12_gram90_left_eq box12133_12_gram90_right_eq box12133_12_gram91_checked box12133_12_gram98_checked

private theorem box12133_12_gram113_run : box12133_12_gram89_right.bind (run row12133Orientation.signs 0 0x0) = box12133_12_gram89_right :=
  run_from_zero row12133Orientation.signs 0 box12133_12_gram89_right

private def box12133_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram89_right 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box12133_12_gram113_left : Option (Grid 12) := box12133_12_gram113_leftRows.map Grid.ofRows
private theorem box12133_12_gram113_left_eq : splitChild? row12133Orientation.signs box12133_12_gram89_right 0 0 1 8 (141863825270063) false = box12133_12_gram113_left := by decide +kernel

private def box12133_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram89_right 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box12133_12_gram113_right : Option (Grid 12) := box12133_12_gram113_rightRows.map Grid.ofRows
private theorem box12133_12_gram113_right_eq : splitChild? row12133Orientation.signs box12133_12_gram89_right 0 0 1 8 (141863825270063) true = box12133_12_gram113_right := by decide +kernel

private def box12133_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031))).map Grid.toRows)
private def box12133_12_gram114_run0 : Option (Grid 12) := box12133_12_gram114_run0Rows.map Grid.ofRows
private theorem box12133_12_gram114_run0_eq : (box12133_12_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031)) = box12133_12_gram114_run0 := by decide +kernel

private theorem box12133_12_gram114_run : box12133_12_gram113_left.bind (run row12133Orientation.signs 7 0x90819031b1989384938143818031) = box12133_12_gram114_run0 :=
  box12133_12_gram114_run0_eq

private def box12133_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram114_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram114_left : Option (Grid 12) := box12133_12_gram114_leftRows.map Grid.ofRows
private theorem box12133_12_gram114_left_eq : splitChild? row12133Orientation.signs box12133_12_gram114_run0 0 0 4 8 (45519169368483) false = box12133_12_gram114_left := by decide +kernel

private def box12133_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram114_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram114_right : Option (Grid 12) := box12133_12_gram114_rightRows.map Grid.ofRows
private theorem box12133_12_gram114_right_eq : splitChild? row12133Orientation.signs box12133_12_gram114_run0 0 0 4 8 (45519169368483) true = box12133_12_gram114_right := by decide +kernel

private def box12133_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram114_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b09891849084ba814081a841))).map Grid.toRows)
private def box12133_12_gram115_run0 : Option (Grid 12) := box12133_12_gram115_run0Rows.map Grid.ofRows
private theorem box12133_12_gram115_run0_eq : (box12133_12_gram114_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b09891849084ba814081a841)) = box12133_12_gram115_run0 := by decide +kernel

private theorem box12133_12_gram115_run : box12133_12_gram114_left.bind (run row12133Orientation.signs 9 0x54b8b580b498b09891849084ba814081a841) = box12133_12_gram115_run0 :=
  box12133_12_gram115_run0_eq

private def box12133_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram115_run0 0 0 1 10 (60713609317741) false).map Grid.toRows)
private def box12133_12_gram115_left : Option (Grid 12) := box12133_12_gram115_leftRows.map Grid.ofRows
private theorem box12133_12_gram115_left_eq : splitChild? row12133Orientation.signs box12133_12_gram115_run0 0 0 1 10 (60713609317741) false = box12133_12_gram115_left := by decide +kernel

private def box12133_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram115_run0 0 0 1 10 (60713609317741) true).map Grid.toRows)
private def box12133_12_gram115_right : Option (Grid 12) := box12133_12_gram115_rightRows.map Grid.ofRows
private theorem box12133_12_gram115_right_eq : splitChild? row12133Orientation.signs box12133_12_gram115_run0 0 0 1 10 (60713609317741) true = box12133_12_gram115_right := by decide +kernel

private def box12133_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram115_left.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1))).map Grid.toRows)
private def box12133_12_gram116_run0 : Option (Grid 12) := box12133_12_gram116_run0Rows.map Grid.ofRows
private theorem box12133_12_gram116_run0_eq : (box12133_12_gram115_left.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1)) = box12133_12_gram116_run0 := by decide +kernel

private theorem box12133_12_gram116_run : box12133_12_gram115_left.bind (run row12133Orientation.signs 10 0x3240421042a121303240421021303240421042a1) = box12133_12_gram116_run0 :=
  box12133_12_gram116_run0_eq

private def box12133_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram116_run0 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram116_left : Option (Grid 12) := box12133_12_gram116_leftRows.map Grid.ofRows
private theorem box12133_12_gram116_left_eq : splitChild? row12133Orientation.signs box12133_12_gram116_run0 0 0 1 8 (130742704493633) false = box12133_12_gram116_left := by decide +kernel

private def box12133_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram116_run0 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram116_right : Option (Grid 12) := box12133_12_gram116_rightRows.map Grid.ofRows
private theorem box12133_12_gram116_right_eq : splitChild? row12133Orientation.signs box12133_12_gram116_run0 0 0 1 8 (130742704493633) true = box12133_12_gram116_right := by decide +kernel

private def box12133_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram116_left.bind (run row12133Orientation.signs 21 0xb3212130321021baba85a285ba71b731b58082404210b398b198b09893849084938143814081a8418031))).map Grid.toRows)
private def box12133_12_gram117_run0 : Option (Grid 12) := box12133_12_gram117_run0Rows.map Grid.ofRows
private theorem box12133_12_gram117_run0_eq : (box12133_12_gram116_left.bind (run row12133Orientation.signs 21 0xb3212130321021baba85a285ba71b731b58082404210b398b198b09893849084938143814081a8418031)) = box12133_12_gram117_run0 := by decide +kernel

private theorem box12133_12_gram117_run : box12133_12_gram116_left.bind (run row12133Orientation.signs 21 0xb3212130321021baba85a285ba71b731b58082404210b398b198b09893849084938143814081a8418031) = box12133_12_gram117_run0 :=
  box12133_12_gram117_run0_eq

def box12133_12_gram117 : Tree 12 := .close 21 0xb3212130321021baba85a285ba71b731b58082404210b398b198b09893849084938143814081a8418031
private theorem box12133_12_gram117_checked : box12133_12_gram117.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram116_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram117_run (by decide +kernel)

private def box12133_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram116_right.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a1438190814081a84180312130))).map Grid.toRows)
private def box12133_12_gram118_run0 : Option (Grid 12) := box12133_12_gram118_run0Rows.map Grid.ofRows
private theorem box12133_12_gram118_run0_eq : (box12133_12_gram116_right.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a1438190814081a84180312130)) = box12133_12_gram118_run0 := by decide +kernel

private theorem box12133_12_gram118_run : box12133_12_gram116_right.bind (run row12133Orientation.signs 27 0xb13232b1b2312130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a1438190814081a84180312130) = box12133_12_gram118_run0 :=
  box12133_12_gram118_run0_eq

def box12133_12_gram118 : Tree 12 := .close 27 0xb13232b1b2312130321021bab398ba85a2859381ba71b731b58082404210b198b09893849184908442a1438190814081a84180312130
private theorem box12133_12_gram118_checked : box12133_12_gram118.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram116_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram118_run (by decide +kernel)

def box12133_12_gram116 : Tree 12 := .split 10 0x3240421042a121303240421021303240421042a1 1 8 (130742704493633) box12133_12_gram117 box12133_12_gram118
private theorem box12133_12_gram116_checked : box12133_12_gram116.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram116_run box12133_12_gram116_left_eq box12133_12_gram116_right_eq box12133_12_gram117_checked box12133_12_gram118_checked

private def box12133_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram115_right.bind (run row12133Orientation.signs 16 0x3240421042a12130324042a121303240421021303240421042a151a4a941a041))).map Grid.toRows)
private def box12133_12_gram119_run0 : Option (Grid 12) := box12133_12_gram119_run0Rows.map Grid.ofRows
private theorem box12133_12_gram119_run0_eq : (box12133_12_gram115_right.bind (run row12133Orientation.signs 16 0x3240421042a12130324042a121303240421021303240421042a151a4a941a041)) = box12133_12_gram119_run0 := by decide +kernel

private theorem box12133_12_gram119_run : box12133_12_gram115_right.bind (run row12133Orientation.signs 16 0x3240421042a12130324042a121303240421021303240421042a151a4a941a041) = box12133_12_gram119_run0 :=
  box12133_12_gram119_run0_eq

private def box12133_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram119_run0 0 0 1 8 (130742704493633) false).map Grid.toRows)
private def box12133_12_gram119_left : Option (Grid 12) := box12133_12_gram119_leftRows.map Grid.ofRows
private theorem box12133_12_gram119_left_eq : splitChild? row12133Orientation.signs box12133_12_gram119_run0 0 0 1 8 (130742704493633) false = box12133_12_gram119_left := by decide +kernel

private def box12133_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram119_run0 0 0 1 8 (130742704493633) true).map Grid.toRows)
private def box12133_12_gram119_right : Option (Grid 12) := box12133_12_gram119_rightRows.map Grid.ofRows
private theorem box12133_12_gram119_right_eq : splitChild? row12133Orientation.signs box12133_12_gram119_run0 0 0 1 8 (130742704493633) true = box12133_12_gram119_right := by decide +kernel

private def box12133_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram119_left.bind (run row12133Orientation.signs 21 0xb13232b1b2a12130321021baba85a285b5a1ba818240421051b8b398b198ba85938493814081a8418031))).map Grid.toRows)
private def box12133_12_gram120_run0 : Option (Grid 12) := box12133_12_gram120_run0Rows.map Grid.ofRows
private theorem box12133_12_gram120_run0_eq : (box12133_12_gram119_left.bind (run row12133Orientation.signs 21 0xb13232b1b2a12130321021baba85a285b5a1ba818240421051b8b398b198ba85938493814081a8418031)) = box12133_12_gram120_run0 := by decide +kernel

private theorem box12133_12_gram120_run : box12133_12_gram119_left.bind (run row12133Orientation.signs 21 0xb13232b1b2a12130321021baba85a285b5a1ba818240421051b8b398b198ba85938493814081a8418031) = box12133_12_gram120_run0 :=
  box12133_12_gram120_run0_eq

def box12133_12_gram120 : Tree 12 := .close 21 0xb13232b1b2a12130321021baba85a285b5a1ba818240421051b8b398b198ba85938493814081a8418031
private theorem box12133_12_gram120_checked : box12133_12_gram120.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram120_run (by decide +kernel)

private def box12133_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram119_right.bind (run row12133Orientation.signs 32 0xb32121b0b1802130321021baba85b052b5a1b2a1a251a890213021ba51a950a9ba85b5a1ba81a251a941a041a890324051a951b8b198b0985098ba859184908442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_12_gram121_run0 : Option (Grid 12) := box12133_12_gram121_run0Rows.map Grid.ofRows
private theorem box12133_12_gram121_run0_eq : (box12133_12_gram119_right.bind (run row12133Orientation.signs 32 0xb32121b0b1802130321021baba85b052b5a1b2a1a251a890213021ba51a950a9ba85b5a1ba81a251a941a041a890324051a951b8b198b0985098ba859184908442a14381a08190814081a84180312130)) = box12133_12_gram121_run0 := by decide +kernel

private def box12133_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram121_run0.bind (run row12133Orientation.signs 8 0xb32121b0b1802130321021baba85b052))).map Grid.toRows)
private def box12133_12_gram121_run32 : Option (Grid 12) := box12133_12_gram121_run32Rows.map Grid.ofRows
private theorem box12133_12_gram121_run32_eq : (box12133_12_gram121_run0.bind (run row12133Orientation.signs 8 0xb32121b0b1802130321021baba85b052)) = box12133_12_gram121_run32 := by decide +kernel

private theorem box12133_12_gram121_run : box12133_12_gram119_right.bind (run row12133Orientation.signs 40 0xb32121b0b1802130321021baba85b052b5a1b2a1a251a890213021ba51a950a9ba85b5a1ba81a251a941a041a890324051a951b8b198b0985098ba859184908442a14381a08190814081a84180312130) = box12133_12_gram121_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xb32121b0b1802130321021baba85b052b5a1b2a1a251a890213021ba51a950a9ba85b5a1ba81a251a941a041a890324051a951b8b198b0985098ba859184908442a14381a08190814081a84180312130 box12133_12_gram121_run0_eq (box12133_12_gram121_run32_eq)

def box12133_12_gram121 : Tree 12 := .close 40 0xb32121b0b1802130321021baba85b052b5a1b2a1a251a890213021ba51a950a9ba85b5a1ba81a251a941a041a890324051a951b8b198b0985098ba859184908442a14381a08190814081a84180312130
private theorem box12133_12_gram121_checked : box12133_12_gram121.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram121_run (by decide +kernel)

def box12133_12_gram119 : Tree 12 := .split 16 0x3240421042a12130324042a121303240421021303240421042a151a4a941a041 1 8 (130742704493633) box12133_12_gram120 box12133_12_gram121
private theorem box12133_12_gram119_checked : box12133_12_gram119.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram119_run box12133_12_gram119_left_eq box12133_12_gram119_right_eq box12133_12_gram120_checked box12133_12_gram121_checked

def box12133_12_gram115 : Tree 12 := .split 9 0x54b8b580b498b09891849084ba814081a841 1 10 (60713609317741) box12133_12_gram116 box12133_12_gram119
private theorem box12133_12_gram115_checked : box12133_12_gram115.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram115_run box12133_12_gram115_left_eq box12133_12_gram115_right_eq box12133_12_gram116_checked box12133_12_gram119_checked

private def box12133_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram114_right.bind (run row12133Orientation.signs 32 0xb13232b1b2312140b1302130321021a442b3b062a2513240213042a551a4b2433240421054b842a560b3b580213054b8b384b184b0845183b58032404210b4985398b0989384908442a143814081))).map Grid.toRows)
private def box12133_12_gram122_run0 : Option (Grid 12) := box12133_12_gram122_run0Rows.map Grid.ofRows
private theorem box12133_12_gram122_run0_eq : (box12133_12_gram114_right.bind (run row12133Orientation.signs 32 0xb13232b1b2312140b1302130321021a442b3b062a2513240213042a551a4b2433240421054b842a560b3b580213054b8b384b184b0845183b58032404210b4985398b0989384908442a143814081)) = box12133_12_gram122_run0 := by decide +kernel

private def box12133_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram122_run0.bind (run row12133Orientation.signs 7 0xb13232b1b2312140b13021303210))).map Grid.toRows)
private def box12133_12_gram122_run32 : Option (Grid 12) := box12133_12_gram122_run32Rows.map Grid.ofRows
private theorem box12133_12_gram122_run32_eq : (box12133_12_gram122_run0.bind (run row12133Orientation.signs 7 0xb13232b1b2312140b13021303210)) = box12133_12_gram122_run32 := by decide +kernel

private theorem box12133_12_gram122_run : box12133_12_gram114_right.bind (run row12133Orientation.signs 39 0xb13232b1b2312140b1302130321021a442b3b062a2513240213042a551a4b2433240421054b842a560b3b580213054b8b384b184b0845183b58032404210b4985398b0989384908442a143814081) = box12133_12_gram122_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb13232b1b2312140b1302130321021a442b3b062a2513240213042a551a4b2433240421054b842a560b3b580213054b8b384b184b0845183b58032404210b4985398b0989384908442a143814081 box12133_12_gram122_run0_eq (box12133_12_gram122_run32_eq)

def box12133_12_gram122 : Tree 12 := .close 39 0xb13232b1b2312140b1302130321021a442b3b062a2513240213042a551a4b2433240421054b842a560b3b580213054b8b384b184b0845183b58032404210b4985398b0989384908442a143814081
private theorem box12133_12_gram122_checked : box12133_12_gram122.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram122_run (by decide +kernel)

def box12133_12_gram114 : Tree 12 := .split 7 0x90819031b1989384938143818031 4 8 (45519169368483) box12133_12_gram115 box12133_12_gram122
private theorem box12133_12_gram114_checked : box12133_12_gram114.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram114_run box12133_12_gram114_left_eq box12133_12_gram114_right_eq box12133_12_gram115_checked box12133_12_gram122_checked

private def box12133_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram113_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_12_gram123_run0 : Option (Grid 12) := box12133_12_gram123_run0Rows.map Grid.ofRows
private theorem box12133_12_gram123_run0_eq : (box12133_12_gram113_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_12_gram123_run0 := by decide +kernel

private theorem box12133_12_gram123_run : box12133_12_gram113_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_12_gram123_run0 :=
  box12133_12_gram123_run0_eq

private def box12133_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram123_run0 0 0 4 8 (45519169368483) false).map Grid.toRows)
private def box12133_12_gram123_left : Option (Grid 12) := box12133_12_gram123_leftRows.map Grid.ofRows
private theorem box12133_12_gram123_left_eq : splitChild? row12133Orientation.signs box12133_12_gram123_run0 0 0 4 8 (45519169368483) false = box12133_12_gram123_left := by decide +kernel

private def box12133_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram123_run0 0 0 4 8 (45519169368483) true).map Grid.toRows)
private def box12133_12_gram123_right : Option (Grid 12) := box12133_12_gram123_rightRows.map Grid.ofRows
private theorem box12133_12_gram123_right_eq : splitChild? row12133Orientation.signs box12133_12_gram123_run0 0 0 4 8 (45519169368483) true = box12133_12_gram123_right := by decide +kernel

private def box12133_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram123_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0985098518390315398b4819381b1989384918443814081))).map Grid.toRows)
private def box12133_12_gram124_run0 : Option (Grid 12) := box12133_12_gram124_run0Rows.map Grid.ofRows
private theorem box12133_12_gram124_run0_eq : (box12133_12_gram123_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0985098518390315398b4819381b1989384918443814081)) = box12133_12_gram124_run0 := by decide +kernel

private theorem box12133_12_gram124_run : box12133_12_gram123_left.bind (run row12133Orientation.signs 15 0x51a454b8b580b0985098518390315398b4819381b1989384918443814081) = box12133_12_gram124_run0 :=
  box12133_12_gram124_run0_eq

private def box12133_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram124_run0 0 0 1 10 (60713609317741) false).map Grid.toRows)
private def box12133_12_gram124_left : Option (Grid 12) := box12133_12_gram124_leftRows.map Grid.ofRows
private theorem box12133_12_gram124_left_eq : splitChild? row12133Orientation.signs box12133_12_gram124_run0 0 0 1 10 (60713609317741) false = box12133_12_gram124_left := by decide +kernel

private def box12133_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram124_run0 0 0 1 10 (60713609317741) true).map Grid.toRows)
private def box12133_12_gram124_right : Option (Grid 12) := box12133_12_gram124_rightRows.map Grid.ofRows
private theorem box12133_12_gram124_right_eq : splitChild? row12133Orientation.signs box12133_12_gram124_run0 0 0 1 10 (60713609317741) true = box12133_12_gram124_right := by decide +kernel

private def box12133_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram124_left.bind (run row12133Orientation.signs 2 0x51a9a941))).map Grid.toRows)
private def box12133_12_gram125_run0 : Option (Grid 12) := box12133_12_gram125_run0Rows.map Grid.ofRows
private theorem box12133_12_gram125_run0_eq : (box12133_12_gram124_left.bind (run row12133Orientation.signs 2 0x51a9a941)) = box12133_12_gram125_run0 := by decide +kernel

private theorem box12133_12_gram125_run : box12133_12_gram124_left.bind (run row12133Orientation.signs 2 0x51a9a941) = box12133_12_gram125_run0 :=
  box12133_12_gram125_run0_eq

private def box12133_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram125_run0 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram125_left : Option (Grid 12) := box12133_12_gram125_leftRows.map Grid.ofRows
private theorem box12133_12_gram125_left_eq : splitChild? row12133Orientation.signs box12133_12_gram125_run0 0 0 1 8 (152984946046492) false = box12133_12_gram125_left := by decide +kernel

private def box12133_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram125_run0 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram125_right : Option (Grid 12) := box12133_12_gram125_rightRows.map Grid.ofRows
private theorem box12133_12_gram125_right_eq : splitChild? row12133Orientation.signs box12133_12_gram125_run0 0 0 1 8 (152984946046492) true = box12133_12_gram125_right := by decide +kernel

private def box12133_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram125_left.bind (run row12133Orientation.signs 16 0xb3212130321021b3321021baba85b5a1ba81a25151b8b398b198ba859381a841))).map Grid.toRows)
private def box12133_12_gram126_run0 : Option (Grid 12) := box12133_12_gram126_run0Rows.map Grid.ofRows
private theorem box12133_12_gram126_run0_eq : (box12133_12_gram125_left.bind (run row12133Orientation.signs 16 0xb3212130321021b3321021baba85b5a1ba81a25151b8b398b198ba859381a841)) = box12133_12_gram126_run0 := by decide +kernel

private theorem box12133_12_gram126_run : box12133_12_gram125_left.bind (run row12133Orientation.signs 16 0xb3212130321021b3321021baba85b5a1ba81a25151b8b398b198ba859381a841) = box12133_12_gram126_run0 :=
  box12133_12_gram126_run0_eq

def box12133_12_gram126 : Tree 12 := .close 16 0xb3212130321021b3321021baba85b5a1ba81a25151b8b398b198ba859381a841
private theorem box12133_12_gram126_checked : box12133_12_gram126.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram125_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram126_run (by decide +kernel)

private def box12133_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram125_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81ba51a251a041b03151b8b398b1985098ba8591844081a8418031))).map Grid.toRows)
private def box12133_12_gram127_run0 : Option (Grid 12) := box12133_12_gram127_run0Rows.map Grid.ofRows
private theorem box12133_12_gram127_run0_eq : (box12133_12_gram125_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81ba51a251a041b03151b8b398b1985098ba8591844081a8418031)) = box12133_12_gram127_run0 := by decide +kernel

private theorem box12133_12_gram127_run : box12133_12_gram125_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81ba51a251a041b03151b8b398b1985098ba8591844081a8418031) = box12133_12_gram127_run0 :=
  box12133_12_gram127_run0_eq

def box12133_12_gram127 : Tree 12 := .close 18 0xb052b5a1b2a150a1ba81ba51a251a041b03151b8b398b1985098ba8591844081a8418031
private theorem box12133_12_gram127_checked : box12133_12_gram127.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram127_run (by decide +kernel)

def box12133_12_gram125 : Tree 12 := .split 2 0x51a9a941 1 8 (152984946046492) box12133_12_gram126 box12133_12_gram127
private theorem box12133_12_gram125_checked : box12133_12_gram125.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram124_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram125_run box12133_12_gram125_left_eq box12133_12_gram125_right_eq box12133_12_gram126_checked box12133_12_gram127_checked

private def box12133_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram124_right.bind (run row12133Orientation.signs 6 0xa25151a9ba85a941a841a041))).map Grid.toRows)
private def box12133_12_gram128_run0 : Option (Grid 12) := box12133_12_gram128_run0Rows.map Grid.ofRows
private theorem box12133_12_gram128_run0_eq : (box12133_12_gram124_right.bind (run row12133Orientation.signs 6 0xa25151a9ba85a941a841a041)) = box12133_12_gram128_run0 := by decide +kernel

private theorem box12133_12_gram128_run : box12133_12_gram124_right.bind (run row12133Orientation.signs 6 0xa25151a9ba85a941a841a041) = box12133_12_gram128_run0 :=
  box12133_12_gram128_run0_eq

private def box12133_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram128_run0 0 0 1 8 (152984946046492) false).map Grid.toRows)
private def box12133_12_gram128_left : Option (Grid 12) := box12133_12_gram128_leftRows.map Grid.ofRows
private theorem box12133_12_gram128_left_eq : splitChild? row12133Orientation.signs box12133_12_gram128_run0 0 0 1 8 (152984946046492) false = box12133_12_gram128_left := by decide +kernel

private def box12133_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram128_run0 0 0 1 8 (152984946046492) true).map Grid.toRows)
private def box12133_12_gram128_right : Option (Grid 12) := box12133_12_gram128_rightRows.map Grid.ofRows
private theorem box12133_12_gram128_right_eq : splitChild? row12133Orientation.signs box12133_12_gram128_run0 0 0 1 8 (152984946046492) true = box12133_12_gram128_right := by decide +kernel

private def box12133_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram128_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a041b198b098b58190814081a8418031))).map Grid.toRows)
private def box12133_12_gram129_run0 : Option (Grid 12) := box12133_12_gram129_run0Rows.map Grid.ofRows
private theorem box12133_12_gram129_run0_eq : (box12133_12_gram128_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a041b198b098b58190814081a8418031)) = box12133_12_gram129_run0 := by decide +kernel

private theorem box12133_12_gram129_run : box12133_12_gram128_left.bind (run row12133Orientation.signs 14 0xb052b5a1b2a150a1ba81ba51a041b198b098b58190814081a8418031) = box12133_12_gram129_run0 :=
  box12133_12_gram129_run0_eq

def box12133_12_gram129 : Tree 12 := .close 14 0xb052b5a1b2a150a1ba81ba51a041b198b098b58190814081a8418031
private theorem box12133_12_gram129_checked : box12133_12_gram129.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram128_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram129_run (by decide +kernel)

private def box12133_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram128_right.bind (run row12133Orientation.signs 11 0x931090b8b052b2a150a1ba81b5819381a081a8418031))).map Grid.toRows)
private def box12133_12_gram130_run0 : Option (Grid 12) := box12133_12_gram130_run0Rows.map Grid.ofRows
private theorem box12133_12_gram130_run0_eq : (box12133_12_gram128_right.bind (run row12133Orientation.signs 11 0x931090b8b052b2a150a1ba81b5819381a081a8418031)) = box12133_12_gram130_run0 := by decide +kernel

private theorem box12133_12_gram130_run : box12133_12_gram128_right.bind (run row12133Orientation.signs 11 0x931090b8b052b2a150a1ba81b5819381a081a8418031) = box12133_12_gram130_run0 :=
  box12133_12_gram130_run0_eq

def box12133_12_gram130 : Tree 12 := .close 11 0x931090b8b052b2a150a1ba81b5819381a081a8418031
private theorem box12133_12_gram130_checked : box12133_12_gram130.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram128_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram130_run (by decide +kernel)

def box12133_12_gram128 : Tree 12 := .split 6 0xa25151a9ba85a941a841a041 1 8 (152984946046492) box12133_12_gram129 box12133_12_gram130
private theorem box12133_12_gram128_checked : box12133_12_gram128.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram124_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram128_run box12133_12_gram128_left_eq box12133_12_gram128_right_eq box12133_12_gram129_checked box12133_12_gram130_checked

def box12133_12_gram124 : Tree 12 := .split 15 0x51a454b8b580b0985098518390315398b4819381b1989384918443814081 1 10 (60713609317741) box12133_12_gram125 box12133_12_gram128
private theorem box12133_12_gram124_checked : box12133_12_gram124.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram124_run box12133_12_gram124_left_eq box12133_12_gram124_right_eq box12133_12_gram125_checked box12133_12_gram128_checked

private def box12133_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram123_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841))).map Grid.toRows)
private def box12133_12_gram131_run0 : Option (Grid 12) := box12133_12_gram131_run0Rows.map Grid.ofRows
private theorem box12133_12_gram131_run0_eq : (box12133_12_gram123_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841)) = box12133_12_gram131_run0 := by decide +kernel

private theorem box12133_12_gram131_run : box12133_12_gram123_right.bind (run row12133Orientation.signs 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841) = box12133_12_gram131_run0 :=
  box12133_12_gram131_run0_eq

private def box12133_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram131_run0 0 0 1 10 (60713609317741) false).map Grid.toRows)
private def box12133_12_gram131_left : Option (Grid 12) := box12133_12_gram131_leftRows.map Grid.ofRows
private theorem box12133_12_gram131_left_eq : splitChild? row12133Orientation.signs box12133_12_gram131_run0 0 0 1 10 (60713609317741) false = box12133_12_gram131_left := by decide +kernel

private def box12133_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram131_run0 0 0 1 10 (60713609317741) true).map Grid.toRows)
private def box12133_12_gram131_right : Option (Grid 12) := box12133_12_gram131_rightRows.map Grid.ofRows
private theorem box12133_12_gram131_right_eq : splitChild? row12133Orientation.signs box12133_12_gram131_run0 0 0 1 10 (60713609317741) true = box12133_12_gram131_right := by decide +kernel

private def box12133_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram131_left.bind (run row12133Orientation.signs 25 0xa152a2b1ba41a2412130321021a442b3b1a2a25142512130321021baba8554a1a25142a551a454b8b5a1ba41ba85ba84a841))).map Grid.toRows)
private def box12133_12_gram132_run0 : Option (Grid 12) := box12133_12_gram132_run0Rows.map Grid.ofRows
private theorem box12133_12_gram132_run0_eq : (box12133_12_gram131_left.bind (run row12133Orientation.signs 25 0xa152a2b1ba41a2412130321021a442b3b1a2a25142512130321021baba8554a1a25142a551a454b8b5a1ba41ba85ba84a841)) = box12133_12_gram132_run0 := by decide +kernel

private theorem box12133_12_gram132_run : box12133_12_gram131_left.bind (run row12133Orientation.signs 25 0xa152a2b1ba41a2412130321021a442b3b1a2a25142512130321021baba8554a1a25142a551a454b8b5a1ba41ba85ba84a841) = box12133_12_gram132_run0 :=
  box12133_12_gram132_run0_eq

def box12133_12_gram132 : Tree 12 := .close 25 0xa152a2b1ba41a2412130321021a442b3b1a2a25142512130321021baba8554a1a25142a551a454b8b5a1ba41ba85ba84a841
private theorem box12133_12_gram132_checked : box12133_12_gram132.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram132_run (by decide +kernel)

private def box12133_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram131_right.bind (run row12133Orientation.signs 19 0xb43242a1a25142512130321021bab19881a5ba85918551a454a1a25154b851a4b5a1ba41a841))).map Grid.toRows)
private def box12133_12_gram133_run0 : Option (Grid 12) := box12133_12_gram133_run0Rows.map Grid.ofRows
private theorem box12133_12_gram133_run0_eq : (box12133_12_gram131_right.bind (run row12133Orientation.signs 19 0xb43242a1a25142512130321021bab19881a5ba85918551a454a1a25154b851a4b5a1ba41a841)) = box12133_12_gram133_run0 := by decide +kernel

private theorem box12133_12_gram133_run : box12133_12_gram131_right.bind (run row12133Orientation.signs 19 0xb43242a1a25142512130321021bab19881a5ba85918551a454a1a25154b851a4b5a1ba41a841) = box12133_12_gram133_run0 :=
  box12133_12_gram133_run0_eq

def box12133_12_gram133 : Tree 12 := .close 19 0xb43242a1a25142512130321021bab19881a5ba85918551a454a1a25154b851a4b5a1ba41a841
private theorem box12133_12_gram133_checked : box12133_12_gram133.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram133_run (by decide +kernel)

def box12133_12_gram131 : Tree 12 := .split 16 0x51a454b8ba85b580ba84b384b184b0845183b4985398b198938443814081a841 1 10 (60713609317741) box12133_12_gram132 box12133_12_gram133
private theorem box12133_12_gram131_checked : box12133_12_gram131.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram131_run box12133_12_gram131_left_eq box12133_12_gram131_right_eq box12133_12_gram132_checked box12133_12_gram133_checked

def box12133_12_gram123 : Tree 12 := .split 1 0x8031 4 8 (45519169368483) box12133_12_gram124 box12133_12_gram131
private theorem box12133_12_gram123_checked : box12133_12_gram123.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram123_run box12133_12_gram123_left_eq box12133_12_gram123_right_eq box12133_12_gram124_checked box12133_12_gram131_checked

def box12133_12_gram113 : Tree 12 := .split 0 0x0 1 8 (141863825270063) box12133_12_gram114 box12133_12_gram123
private theorem box12133_12_gram113_checked : box12133_12_gram113.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram89_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram113_run box12133_12_gram113_left_eq box12133_12_gram113_right_eq box12133_12_gram114_checked box12133_12_gram123_checked

def box12133_12_gram89 : Tree 12 := .split 1 0x9184 1 10 (49338460039980) box12133_12_gram90 box12133_12_gram113
theorem box12133_12_gram89_checked : box12133_12_gram89.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram89_run box12133_12_gram89_left_eq box12133_12_gram89_right_eq box12133_12_gram90_checked box12133_12_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
