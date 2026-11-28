module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram90_run : box12133_13_gram89_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram89_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram89_left

private def box12133_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_left 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram90_left : Option (Grid 12) := box12133_13_gram90_leftRows.map Grid.ofRows
private theorem box12133_13_gram90_left_eq : splitChild? row12133Orientation.signs box12133_13_gram89_left 0 0 1 8 (142481401950508) false = box12133_13_gram90_left := by decide +kernel

private def box12133_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram89_left 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram90_right : Option (Grid 12) := box12133_13_gram90_rightRows.map Grid.ofRows
private theorem box12133_13_gram90_right_eq : splitChild? row12133Orientation.signs box12133_13_gram89_left 0 0 1 8 (142481401950508) true = box12133_13_gram90_right := by decide +kernel

private def box12133_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram90_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031))).map Grid.toRows)
private def box12133_13_gram91_run0 : Option (Grid 12) := box12133_13_gram91_run0Rows.map Grid.ofRows
private theorem box12133_13_gram91_run0_eq : (box12133_13_gram90_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031)) = box12133_13_gram91_run0 := by decide +kernel

private theorem box12133_13_gram91_run : box12133_13_gram90_left.bind (run row12133Orientation.signs 17 0x324042102130324042102130324042a1908190314210938493814381408187318031) = box12133_13_gram91_run0 :=
  box12133_13_gram91_run0_eq

private def box12133_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram91_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram91_left : Option (Grid 12) := box12133_13_gram91_leftRows.map Grid.ofRows
private theorem box12133_13_gram91_left_eq : splitChild? row12133Orientation.signs box12133_13_gram91_run0 0 0 4 8 (46538611935024) false = box12133_13_gram91_left := by decide +kernel

private def box12133_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram91_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram91_right : Option (Grid 12) := box12133_13_gram91_rightRows.map Grid.ofRows
private theorem box12133_13_gram91_right_eq : splitChild? row12133Orientation.signs box12133_13_gram91_run0 0 0 4 8 (46538611935024) true = box12133_13_gram91_right := by decide +kernel

private def box12133_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081))).map Grid.toRows)
private def box12133_13_gram92_run0 : Option (Grid 12) := box12133_13_gram92_run0Rows.map Grid.ofRows
private theorem box12133_13_gram92_run0_eq : (box12133_13_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081)) = box12133_13_gram92_run0 := by decide +kernel

private theorem box12133_13_gram92_run : box12133_13_gram91_left.bind (run row12133Orientation.signs 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081) = box12133_13_gram92_run0 :=
  box12133_13_gram92_run0_eq

private def box12133_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram92_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram92_left : Option (Grid 12) := box12133_13_gram92_leftRows.map Grid.ofRows
private theorem box12133_13_gram92_left_eq : splitChild? row12133Orientation.signs box12133_13_gram92_run0 0 0 1 10 (39012147960655) false = box12133_13_gram92_left := by decide +kernel

private def box12133_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram92_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram92_right : Option (Grid 12) := box12133_13_gram92_rightRows.map Grid.ofRows
private theorem box12133_13_gram92_right_eq : splitChild? row12133Orientation.signs box12133_13_gram92_run0 0 0 1 10 (39012147960655) true = box12133_13_gram92_right := by decide +kernel

private def box12133_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram92_left.bind (run row12133Orientation.signs 31 0x813080b990b8b062b2a1a285607270a1a87172b687b3a073a3b1a2b1b7a1b2a1ba71a28570b3b7a1ba81a8718240421087b3b7a1ba81ba41a841a0412130))).map Grid.toRows)
private def box12133_13_gram93_run0 : Option (Grid 12) := box12133_13_gram93_run0Rows.map Grid.ofRows
private theorem box12133_13_gram93_run0_eq : (box12133_13_gram92_left.bind (run row12133Orientation.signs 31 0x813080b990b8b062b2a1a285607270a1a87172b687b3a073a3b1a2b1b7a1b2a1ba71a28570b3b7a1ba81a8718240421087b3b7a1ba81ba41a841a0412130)) = box12133_13_gram93_run0 := by decide +kernel

private theorem box12133_13_gram93_run : box12133_13_gram92_left.bind (run row12133Orientation.signs 31 0x813080b990b8b062b2a1a285607270a1a87172b687b3a073a3b1a2b1b7a1b2a1ba71a28570b3b7a1ba81a8718240421087b3b7a1ba81ba41a841a0412130) = box12133_13_gram93_run0 :=
  box12133_13_gram93_run0_eq

def box12133_13_gram93 : Tree 12 := .close 31 0x813080b990b8b062b2a1a285607270a1a87172b687b3a073a3b1a2b1b7a1b2a1ba71a28570b3b7a1ba81a8718240421087b3b7a1ba81ba41a841a0412130
private theorem box12133_13_gram93_checked : box12133_13_gram93.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram93_run (by decide +kernel)

private def box12133_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram92_right.bind (run row12133Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130))).map Grid.toRows)
private def box12133_13_gram94_run0 : Option (Grid 12) := box12133_13_gram94_run0Rows.map Grid.ofRows
private theorem box12133_13_gram94_run0_eq : (box12133_13_gram92_right.bind (run row12133Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130)) = box12133_13_gram94_run0 := by decide +kernel

private theorem box12133_13_gram94_run : box12133_13_gram92_right.bind (run row12133Orientation.signs 15 0x324042102130324042102130324042102130324042102130324042102130) = box12133_13_gram94_run0 :=
  box12133_13_gram94_run0_eq

private def box12133_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram94_run0 0 0 1 8 (131401637969664) false).map Grid.toRows)
private def box12133_13_gram94_left : Option (Grid 12) := box12133_13_gram94_leftRows.map Grid.ofRows
private theorem box12133_13_gram94_left_eq : splitChild? row12133Orientation.signs box12133_13_gram94_run0 0 0 1 8 (131401637969664) false = box12133_13_gram94_left := by decide +kernel

private def box12133_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram94_run0 0 0 1 8 (131401637969664) true).map Grid.toRows)
private def box12133_13_gram94_right : Option (Grid 12) := box12133_13_gram94_rightRows.map Grid.ofRows
private theorem box12133_13_gram94_right_eq : splitChild? row12133Orientation.signs box12133_13_gram94_run0 0 0 1 8 (131401637969664) true = box12133_13_gram94_right := by decide +kernel

private def box12133_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram94_left.bind (run row12133Orientation.signs 13 0xb0626032b231324021404210b198b09842b34381908140818031))).map Grid.toRows)
private def box12133_13_gram95_run0 : Option (Grid 12) := box12133_13_gram95_run0Rows.map Grid.ofRows
private theorem box12133_13_gram95_run0_eq : (box12133_13_gram94_left.bind (run row12133Orientation.signs 13 0xb0626032b231324021404210b198b09842b34381908140818031)) = box12133_13_gram95_run0 := by decide +kernel

private theorem box12133_13_gram95_run : box12133_13_gram94_left.bind (run row12133Orientation.signs 13 0xb0626032b231324021404210b198b09842b34381908140818031) = box12133_13_gram95_run0 :=
  box12133_13_gram95_run0_eq

def box12133_13_gram95 : Tree 12 := .close 13 0xb0626032b231324021404210b198b09842b34381908140818031
private theorem box12133_13_gram95_checked : box12133_13_gram95.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram95_run (by decide +kernel)

private def box12133_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram94_right.bind (run row12133Orientation.signs 22 0xb180813080b990b8b0626032b23132404210b398b198b0989384918442b3b481938143819081408180312130))).map Grid.toRows)
private def box12133_13_gram96_run0 : Option (Grid 12) := box12133_13_gram96_run0Rows.map Grid.ofRows
private theorem box12133_13_gram96_run0_eq : (box12133_13_gram94_right.bind (run row12133Orientation.signs 22 0xb180813080b990b8b0626032b23132404210b398b198b0989384918442b3b481938143819081408180312130)) = box12133_13_gram96_run0 := by decide +kernel

private theorem box12133_13_gram96_run : box12133_13_gram94_right.bind (run row12133Orientation.signs 22 0xb180813080b990b8b0626032b23132404210b398b198b0989384918442b3b481938143819081408180312130) = box12133_13_gram96_run0 :=
  box12133_13_gram96_run0_eq

def box12133_13_gram96 : Tree 12 := .close 22 0xb180813080b990b8b0626032b23132404210b398b198b0989384918442b3b481938143819081408180312130
private theorem box12133_13_gram96_checked : box12133_13_gram96.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram96_run (by decide +kernel)

def box12133_13_gram94 : Tree 12 := .split 15 0x324042102130324042102130324042102130324042102130324042102130 1 8 (131401637969664) box12133_13_gram95 box12133_13_gram96
private theorem box12133_13_gram94_checked : box12133_13_gram94.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram94_run box12133_13_gram94_left_eq box12133_13_gram94_right_eq box12133_13_gram95_checked box12133_13_gram96_checked

def box12133_13_gram92 : Tree 12 := .split 21 0x324042102130324042102130324042102130b3989381b7313240b498b198b09893849184908443814081 1 10 (39012147960655) box12133_13_gram93 box12133_13_gram94
private theorem box12133_13_gram92_checked : box12133_13_gram92.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram92_run box12133_13_gram92_left_eq box12133_13_gram92_right_eq box12133_13_gram93_checked box12133_13_gram94_checked

private def box12133_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram91_right.bind (run row12133Orientation.signs 21 0xb13232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130))).map Grid.toRows)
private def box12133_13_gram97_run0 : Option (Grid 12) := box12133_13_gram97_run0Rows.map Grid.ofRows
private theorem box12133_13_gram97_run0_eq : (box12133_13_gram91_right.bind (run row12133Orientation.signs 21 0xb13232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130)) = box12133_13_gram97_run0 := by decide +kernel

private theorem box12133_13_gram97_run : box12133_13_gram91_right.bind (run row12133Orientation.signs 21 0xb13232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130) = box12133_13_gram97_run0 :=
  box12133_13_gram97_run0_eq

def box12133_13_gram97 : Tree 12 := .close 21 0xb13232b1b23121402130321042b321402130b384b18442b332404210b498b398b1989384438140812130
private theorem box12133_13_gram97_checked : box12133_13_gram97.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram97_run (by decide +kernel)

def box12133_13_gram91 : Tree 12 := .split 17 0x324042102130324042102130324042a1908190314210938493814381408187318031 4 8 (46538611935024) box12133_13_gram92 box12133_13_gram97
private theorem box12133_13_gram91_checked : box12133_13_gram91.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram91_run box12133_13_gram91_left_eq box12133_13_gram91_right_eq box12133_13_gram92_checked box12133_13_gram97_checked

private def box12133_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram90_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_13_gram98_run0 : Option (Grid 12) := box12133_13_gram98_run0Rows.map Grid.ofRows
private theorem box12133_13_gram98_run0_eq : (box12133_13_gram90_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_13_gram98_run0 := by decide +kernel

private theorem box12133_13_gram98_run : box12133_13_gram90_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_13_gram98_run0 :=
  box12133_13_gram98_run0_eq

private def box12133_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram98_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram98_left : Option (Grid 12) := box12133_13_gram98_leftRows.map Grid.ofRows
private theorem box12133_13_gram98_left_eq : splitChild? row12133Orientation.signs box12133_13_gram98_run0 0 0 4 8 (46538611935024) false = box12133_13_gram98_left := by decide +kernel

private def box12133_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram98_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram98_right : Option (Grid 12) := box12133_13_gram98_rightRows.map Grid.ofRows
private theorem box12133_13_gram98_right_eq : splitChild? row12133Orientation.signs box12133_13_gram98_run0 0 0 4 8 (46538611935024) true = box12133_13_gram98_right := by decide +kernel

private def box12133_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram98_left.bind (run row12133Orientation.signs 4 0x9031b498b1989184))).map Grid.toRows)
private def box12133_13_gram99_run0 : Option (Grid 12) := box12133_13_gram99_run0Rows.map Grid.ofRows
private theorem box12133_13_gram99_run0_eq : (box12133_13_gram98_left.bind (run row12133Orientation.signs 4 0x9031b498b1989184)) = box12133_13_gram99_run0 := by decide +kernel

private theorem box12133_13_gram99_run : box12133_13_gram98_left.bind (run row12133Orientation.signs 4 0x9031b498b1989184) = box12133_13_gram99_run0 :=
  box12133_13_gram99_run0_eq

private def box12133_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram99_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram99_left : Option (Grid 12) := box12133_13_gram99_leftRows.map Grid.ofRows
private theorem box12133_13_gram99_left_eq : splitChild? row12133Orientation.signs box12133_13_gram99_run0 0 0 1 10 (39012147960655) false = box12133_13_gram99_left := by decide +kernel

private def box12133_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram99_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram99_right : Option (Grid 12) := box12133_13_gram99_rightRows.map Grid.ofRows
private theorem box12133_13_gram99_right_eq : splitChild? row12133Orientation.signs box12133_13_gram99_run0 0 0 1 10 (39012147960655) true = box12133_13_gram99_right := by decide +kernel

private def box12133_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841))).map Grid.toRows)
private def box12133_13_gram100_run0 : Option (Grid 12) := box12133_13_gram100_run0Rows.map Grid.ofRows
private theorem box12133_13_gram100_run0_eq : (box12133_13_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841)) = box12133_13_gram100_run0 := by decide +kernel

private theorem box12133_13_gram100_run : box12133_13_gram99_left.bind (run row12133Orientation.signs 3 0x42a1ba81a841) = box12133_13_gram100_run0 :=
  box12133_13_gram100_run0_eq

private def box12133_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram100_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram100_left : Option (Grid 12) := box12133_13_gram100_leftRows.map Grid.ofRows
private theorem box12133_13_gram100_left_eq : splitChild? row12133Orientation.signs box12133_13_gram100_run0 0 0 1 8 (153561165931352) false = box12133_13_gram100_left := by decide +kernel

private def box12133_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram100_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram100_right : Option (Grid 12) := box12133_13_gram100_rightRows.map Grid.ofRows
private theorem box12133_13_gram100_right_eq : splitChild? row12133Orientation.signs box12133_13_gram100_run0 0 0 1 8 (153561165931352) true = box12133_13_gram100_right := by decide +kernel

private def box12133_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram100_left.bind (run row12133Orientation.signs 30 0xb062b231324021304210321060722130321021b772b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031))).map Grid.toRows)
private def box12133_13_gram101_run0 : Option (Grid 12) := box12133_13_gram101_run0Rows.map Grid.ofRows
private theorem box12133_13_gram101_run0_eq : (box12133_13_gram100_left.bind (run row12133Orientation.signs 30 0xb062b231324021304210321060722130321021b772b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031)) = box12133_13_gram101_run0 := by decide +kernel

private theorem box12133_13_gram101_run : box12133_13_gram100_left.bind (run row12133Orientation.signs 30 0xb062b231324021304210321060722130321021b772b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031) = box12133_13_gram101_run0 :=
  box12133_13_gram101_run0_eq

def box12133_13_gram101 : Tree 12 := .close 30 0xb062b231324021304210321060722130321021b772b642b370b3b7a1b481ba71ba41b731b23132404210b398b198b098938493814381908140818031
private theorem box12133_13_gram101_checked : box12133_13_gram101.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram101_run (by decide +kernel)

private def box12133_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram100_right.bind (run row12133Orientation.signs 23 0xb3212130321021b332402130421042b33240213042b332404210b398b48193814031b19893849184438140818031))).map Grid.toRows)
private def box12133_13_gram102_run0 : Option (Grid 12) := box12133_13_gram102_run0Rows.map Grid.ofRows
private theorem box12133_13_gram102_run0_eq : (box12133_13_gram100_right.bind (run row12133Orientation.signs 23 0xb3212130321021b332402130421042b33240213042b332404210b398b48193814031b19893849184438140818031)) = box12133_13_gram102_run0 := by decide +kernel

private theorem box12133_13_gram102_run : box12133_13_gram100_right.bind (run row12133Orientation.signs 23 0xb3212130321021b332402130421042b33240213042b332404210b398b48193814031b19893849184438140818031) = box12133_13_gram102_run0 :=
  box12133_13_gram102_run0_eq

def box12133_13_gram102 : Tree 12 := .close 23 0xb3212130321021b332402130421042b33240213042b332404210b398b48193814031b19893849184438140818031
private theorem box12133_13_gram102_checked : box12133_13_gram102.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram102_run (by decide +kernel)

def box12133_13_gram100 : Tree 12 := .split 3 0x42a1ba81a841 1 8 (153561165931352) box12133_13_gram101 box12133_13_gram102
private theorem box12133_13_gram100_checked : box12133_13_gram100.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram100_run box12133_13_gram100_left_eq box12133_13_gram100_right_eq box12133_13_gram101_checked box12133_13_gram102_checked

private def box12133_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram99_right.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_13_gram103_run0 : Option (Grid 12) := box12133_13_gram103_run0Rows.map Grid.ofRows
private theorem box12133_13_gram103_run0_eq : (box12133_13_gram99_right.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_13_gram103_run0 := by decide +kernel

private theorem box12133_13_gram103_run : box12133_13_gram99_right.bind (run row12133Orientation.signs 1 0x42a1) = box12133_13_gram103_run0 :=
  box12133_13_gram103_run0_eq

private def box12133_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram103_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram103_left : Option (Grid 12) := box12133_13_gram103_leftRows.map Grid.ofRows
private theorem box12133_13_gram103_left_eq : splitChild? row12133Orientation.signs box12133_13_gram103_run0 0 0 1 8 (153561165931352) false = box12133_13_gram103_left := by decide +kernel

private def box12133_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram103_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram103_right : Option (Grid 12) := box12133_13_gram103_rightRows.map Grid.ofRows
private theorem box12133_13_gram103_right_eq : splitChild? row12133Orientation.signs box12133_13_gram103_run0 0 0 1 8 (153561165931352) true = box12133_13_gram103_right := by decide +kernel

private def box12133_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031))).map Grid.toRows)
private def box12133_13_gram104_run0 : Option (Grid 12) := box12133_13_gram104_run0Rows.map Grid.ofRows
private theorem box12133_13_gram104_run0_eq : (box12133_13_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031)) = box12133_13_gram104_run0 := by decide +kernel

private theorem box12133_13_gram104_run : box12133_13_gram103_left.bind (run row12133Orientation.signs 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031) = box12133_13_gram104_run0 :=
  box12133_13_gram104_run0_eq

def box12133_13_gram104 : Tree 12 := .close 21 0xb3212130321021b33240421042b33240213042b3b481b23132404210b398b19893849381438140818031
private theorem box12133_13_gram104_checked : box12133_13_gram104.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram104_run (by decide +kernel)

private def box12133_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram103_right.bind (run row12133Orientation.signs 32 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1b2a1ba51a25190313240421051a9b3985398ba855183ba819381a941b7314031b580538051b85398b198b09850989384918490849381438190814081a8418031))).map Grid.toRows)
private def box12133_13_gram105_run0 : Option (Grid 12) := box12133_13_gram105_run0Rows.map Grid.ofRows
private theorem box12133_13_gram105_run0_eq : (box12133_13_gram103_right.bind (run row12133Orientation.signs 32 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1b2a1ba51a25190313240421051a9b3985398ba855183ba819381a941b7314031b580538051b85398b198b09850989384918490849381438190814081a8418031)) = box12133_13_gram105_run0 := by decide +kernel

private def box12133_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram105_run0.bind (run row12133Orientation.signs 25 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1))).map Grid.toRows)
private def box12133_13_gram105_run32 : Option (Grid 12) := box12133_13_gram105_run32Rows.map Grid.ofRows
private theorem box12133_13_gram105_run32_eq : (box12133_13_gram105_run0.bind (run row12133Orientation.signs 25 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1)) = box12133_13_gram105_run32 := by decide +kernel

private theorem box12133_13_gram105_run : box12133_13_gram103_right.bind (run row12133Orientation.signs 57 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1b2a1ba51a25190313240421051a9b3985398ba855183ba819381a941b7314031b580538051b85398b198b09850989384918490849381438190814081a8418031) = box12133_13_gram105_run32 :=
  run_from_eq row12133Orientation.signs 32 25 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1b2a1ba51a25190313240421051a9b3985398ba855183ba819381a941b7314031b580538051b85398b198b09850989384918490849381438190814081a8418031 box12133_13_gram105_run0_eq (box12133_13_gram105_run32_eq)

def box12133_13_gram105 : Tree 12 := .close 57 0xb062b2a1a271ba51a251b18021306072b0623240421072b670b36072b7a1b2a142a1ba51a2512130b09872b670b35183b7a1b2a1ba51a25190313240421051a9b3985398ba855183ba819381a941b7314031b580538051b85398b198b09850989384918490849381438190814081a8418031
private theorem box12133_13_gram105_checked : box12133_13_gram105.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram105_run (by decide +kernel)

def box12133_13_gram103 : Tree 12 := .split 1 0x42a1 1 8 (153561165931352) box12133_13_gram104 box12133_13_gram105
private theorem box12133_13_gram103_checked : box12133_13_gram103.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram103_run box12133_13_gram103_left_eq box12133_13_gram103_right_eq box12133_13_gram104_checked box12133_13_gram105_checked

def box12133_13_gram99 : Tree 12 := .split 4 0x9031b498b1989184 1 10 (39012147960655) box12133_13_gram100 box12133_13_gram103
private theorem box12133_13_gram99_checked : box12133_13_gram99.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram99_run box12133_13_gram99_left_eq box12133_13_gram99_right_eq box12133_13_gram100_checked box12133_13_gram103_checked

private def box12133_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram98_right.bind (run row12133Orientation.signs 7 0x54b8b580b384b084b49843814081))).map Grid.toRows)
private def box12133_13_gram106_run0 : Option (Grid 12) := box12133_13_gram106_run0Rows.map Grid.ofRows
private theorem box12133_13_gram106_run0_eq : (box12133_13_gram98_right.bind (run row12133Orientation.signs 7 0x54b8b580b384b084b49843814081)) = box12133_13_gram106_run0 := by decide +kernel

private theorem box12133_13_gram106_run : box12133_13_gram98_right.bind (run row12133Orientation.signs 7 0x54b8b580b384b084b49843814081) = box12133_13_gram106_run0 :=
  box12133_13_gram106_run0_eq

private def box12133_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram106_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram106_left : Option (Grid 12) := box12133_13_gram106_leftRows.map Grid.ofRows
private theorem box12133_13_gram106_left_eq : splitChild? row12133Orientation.signs box12133_13_gram106_run0 0 0 1 10 (39012147960655) false = box12133_13_gram106_left := by decide +kernel

private def box12133_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram106_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram106_right : Option (Grid 12) := box12133_13_gram106_rightRows.map Grid.ofRows
private theorem box12133_13_gram106_right_eq : splitChild? row12133Orientation.signs box12133_13_gram106_run0 0 0 1 10 (39012147960655) true = box12133_13_gram106_right := by decide +kernel

private def box12133_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram106_left.bind (run row12133Orientation.signs 3 0x87b3ba8442a1))).map Grid.toRows)
private def box12133_13_gram107_run0 : Option (Grid 12) := box12133_13_gram107_run0Rows.map Grid.ofRows
private theorem box12133_13_gram107_run0_eq : (box12133_13_gram106_left.bind (run row12133Orientation.signs 3 0x87b3ba8442a1)) = box12133_13_gram107_run0 := by decide +kernel

private theorem box12133_13_gram107_run : box12133_13_gram106_left.bind (run row12133Orientation.signs 3 0x87b3ba8442a1) = box12133_13_gram107_run0 :=
  box12133_13_gram107_run0_eq

private def box12133_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram107_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram107_left : Option (Grid 12) := box12133_13_gram107_leftRows.map Grid.ofRows
private theorem box12133_13_gram107_left_eq : splitChild? row12133Orientation.signs box12133_13_gram107_run0 0 0 1 8 (153561165931352) false = box12133_13_gram107_left := by decide +kernel

private def box12133_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram107_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram107_right : Option (Grid 12) := box12133_13_gram107_rightRows.map Grid.ofRows
private theorem box12133_13_gram107_right_eq : splitChild? row12133Orientation.signs box12133_13_gram107_run0 0 0 1 8 (153561165931352) true = box12133_13_gram107_right := by decide +kernel

private def box12133_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram107_left.bind (run row12133Orientation.signs 21 0xb076b0847083607287a172b687b370b3b7a1ba71b731b23132404210b198ba8591844081a871a8418031))).map Grid.toRows)
private def box12133_13_gram108_run0 : Option (Grid 12) := box12133_13_gram108_run0Rows.map Grid.ofRows
private theorem box12133_13_gram108_run0_eq : (box12133_13_gram107_left.bind (run row12133Orientation.signs 21 0xb076b0847083607287a172b687b370b3b7a1ba71b731b23132404210b198ba8591844081a871a8418031)) = box12133_13_gram108_run0 := by decide +kernel

private theorem box12133_13_gram108_run : box12133_13_gram107_left.bind (run row12133Orientation.signs 21 0xb076b0847083607287a172b687b370b3b7a1ba71b731b23132404210b198ba8591844081a871a8418031) = box12133_13_gram108_run0 :=
  box12133_13_gram108_run0_eq

def box12133_13_gram108 : Tree 12 := .close 21 0xb076b0847083607287a172b687b370b3b7a1ba71b731b23132404210b198ba8591844081a871a8418031
private theorem box12133_13_gram108_checked : box12133_13_gram108.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram108_run (by decide +kernel)

private def box12133_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram107_right.bind (run row12133Orientation.signs 19 0xb062603232b12130321021b3b23132404210213042b332404210b198b384b184438140818031))).map Grid.toRows)
private def box12133_13_gram109_run0 : Option (Grid 12) := box12133_13_gram109_run0Rows.map Grid.ofRows
private theorem box12133_13_gram109_run0_eq : (box12133_13_gram107_right.bind (run row12133Orientation.signs 19 0xb062603232b12130321021b3b23132404210213042b332404210b198b384b184438140818031)) = box12133_13_gram109_run0 := by decide +kernel

private theorem box12133_13_gram109_run : box12133_13_gram107_right.bind (run row12133Orientation.signs 19 0xb062603232b12130321021b3b23132404210213042b332404210b198b384b184438140818031) = box12133_13_gram109_run0 :=
  box12133_13_gram109_run0_eq

def box12133_13_gram109 : Tree 12 := .close 19 0xb062603232b12130321021b3b23132404210213042b332404210b198b384b184438140818031
private theorem box12133_13_gram109_checked : box12133_13_gram109.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram109_run (by decide +kernel)

def box12133_13_gram107 : Tree 12 := .split 3 0x87b3ba8442a1 1 8 (153561165931352) box12133_13_gram108 box12133_13_gram109
private theorem box12133_13_gram107_checked : box12133_13_gram107.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram107_run box12133_13_gram107_left_eq box12133_13_gram107_right_eq box12133_13_gram108_checked box12133_13_gram109_checked

private def box12133_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_13_gram110_run0 : Option (Grid 12) := box12133_13_gram110_run0Rows.map Grid.ofRows
private theorem box12133_13_gram110_run0_eq : (box12133_13_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_13_gram110_run0 := by decide +kernel

private theorem box12133_13_gram110_run : box12133_13_gram106_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_13_gram110_run0 :=
  box12133_13_gram110_run0_eq

private def box12133_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram110_run0 0 0 1 8 (153561165931352) false).map Grid.toRows)
private def box12133_13_gram110_left : Option (Grid 12) := box12133_13_gram110_leftRows.map Grid.ofRows
private theorem box12133_13_gram110_left_eq : splitChild? row12133Orientation.signs box12133_13_gram110_run0 0 0 1 8 (153561165931352) false = box12133_13_gram110_left := by decide +kernel

private def box12133_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram110_run0 0 0 1 8 (153561165931352) true).map Grid.toRows)
private def box12133_13_gram110_right : Option (Grid 12) := box12133_13_gram110_rightRows.map Grid.ofRows
private theorem box12133_13_gram110_right_eq : splitChild? row12133Orientation.signs box12133_13_gram110_run0 0 0 1 8 (153561165931352) true = box12133_13_gram110_right := by decide +kernel

private def box12133_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram110_left.bind (run row12133Orientation.signs 25 0x402142b021b0b180b1302130321040b821b3b062b23132402140213042b360b332404210b198b3849184b084438140818031))).map Grid.toRows)
private def box12133_13_gram111_run0 : Option (Grid 12) := box12133_13_gram111_run0Rows.map Grid.ofRows
private theorem box12133_13_gram111_run0_eq : (box12133_13_gram110_left.bind (run row12133Orientation.signs 25 0x402142b021b0b180b1302130321040b821b3b062b23132402140213042b360b332404210b198b3849184b084438140818031)) = box12133_13_gram111_run0 := by decide +kernel

private theorem box12133_13_gram111_run : box12133_13_gram110_left.bind (run row12133Orientation.signs 25 0x402142b021b0b180b1302130321040b821b3b062b23132402140213042b360b332404210b198b3849184b084438140818031) = box12133_13_gram111_run0 :=
  box12133_13_gram111_run0_eq

def box12133_13_gram111 : Tree 12 := .close 25 0x402142b021b0b180b1302130321040b821b3b062b23132402140213042b360b332404210b198b3849184b084438140818031
private theorem box12133_13_gram111_checked : box12133_13_gram111.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram111_run (by decide +kernel)

private def box12133_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram110_right.bind (run row12133Orientation.signs 32 0x7152713232b175a172a1a2512130321072b651a421b3b7a1b231324021402130421054b8ba8542b3b5a132402130ba8542b35183ba71b731b580324042105398b198ba84b38493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_13_gram112_run0 : Option (Grid 12) := box12133_13_gram112_run0Rows.map Grid.ofRows
private theorem box12133_13_gram112_run0_eq : (box12133_13_gram110_right.bind (run row12133Orientation.signs 32 0x7152713232b175a172a1a2512130321072b651a421b3b7a1b231324021402130421054b8ba8542b3b5a132402130ba8542b35183ba71b731b580324042105398b198ba84b38493849184b08443814081a8418031)) = box12133_13_gram112_run0 := by decide +kernel

private def box12133_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram112_run0.bind (run row12133Orientation.signs 10 0x7152713232b175a172a1a2512130321072b651a4))).map Grid.toRows)
private def box12133_13_gram112_run32 : Option (Grid 12) := box12133_13_gram112_run32Rows.map Grid.ofRows
private theorem box12133_13_gram112_run32_eq : (box12133_13_gram112_run0.bind (run row12133Orientation.signs 10 0x7152713232b175a172a1a2512130321072b651a4)) = box12133_13_gram112_run32 := by decide +kernel

private theorem box12133_13_gram112_run : box12133_13_gram110_right.bind (run row12133Orientation.signs 42 0x7152713232b175a172a1a2512130321072b651a421b3b7a1b231324021402130421054b8ba8542b3b5a132402130ba8542b35183ba71b731b580324042105398b198ba84b38493849184b08443814081a8418031) = box12133_13_gram112_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x7152713232b175a172a1a2512130321072b651a421b3b7a1b231324021402130421054b8ba8542b3b5a132402130ba8542b35183ba71b731b580324042105398b198ba84b38493849184b08443814081a8418031 box12133_13_gram112_run0_eq (box12133_13_gram112_run32_eq)

def box12133_13_gram112 : Tree 12 := .close 42 0x7152713232b175a172a1a2512130321072b651a421b3b7a1b231324021402130421054b8ba8542b3b5a132402130ba8542b35183ba71b731b580324042105398b198ba84b38493849184b08443814081a8418031
private theorem box12133_13_gram112_checked : box12133_13_gram112.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram112_run (by decide +kernel)

def box12133_13_gram110 : Tree 12 := .split 2 0x51a442a1 1 8 (153561165931352) box12133_13_gram111 box12133_13_gram112
private theorem box12133_13_gram110_checked : box12133_13_gram110.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram110_run box12133_13_gram110_left_eq box12133_13_gram110_right_eq box12133_13_gram111_checked box12133_13_gram112_checked

def box12133_13_gram106 : Tree 12 := .split 7 0x54b8b580b384b084b49843814081 1 10 (39012147960655) box12133_13_gram107 box12133_13_gram110
private theorem box12133_13_gram106_checked : box12133_13_gram106.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram98_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram106_run box12133_13_gram106_left_eq box12133_13_gram106_right_eq box12133_13_gram107_checked box12133_13_gram110_checked

def box12133_13_gram98 : Tree 12 := .split 1 0x8031 4 8 (46538611935024) box12133_13_gram99 box12133_13_gram106
private theorem box12133_13_gram98_checked : box12133_13_gram98.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram98_run box12133_13_gram98_left_eq box12133_13_gram98_right_eq box12133_13_gram99_checked box12133_13_gram106_checked

def box12133_13_gram90 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram91 box12133_13_gram98
theorem box12133_13_gram90_checked : box12133_13_gram90.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram90_run box12133_13_gram90_left_eq box12133_13_gram90_right_eq box12133_13_gram91_checked box12133_13_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
