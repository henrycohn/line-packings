module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram26_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_7_gram27_run0 : Option (Grid 12) := box27919_7_gram27_run0Rows.map Grid.ofRows
private theorem box27919_7_gram27_run0_eq : (box27919_7_gram26_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_7_gram27_run0 := by decide +kernel

private theorem box27919_7_gram27_run : box27919_7_gram26_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_7_gram27_run0 :=
  box27919_7_gram27_run0_eq

private def box27919_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram27_run0 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27919_7_gram27_left : Option (Grid 12) := box27919_7_gram27_leftRows.map Grid.ofRows
private theorem box27919_7_gram27_left_eq : splitChild? row27919Orientation.signs box27919_7_gram27_run0 0 0 1 7 (-90745389818229) false = box27919_7_gram27_left := by decide +kernel

private def box27919_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram27_run0 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27919_7_gram27_right : Option (Grid 12) := box27919_7_gram27_rightRows.map Grid.ofRows
private theorem box27919_7_gram27_right_eq : splitChild? row27919Orientation.signs box27919_7_gram27_run0 0 0 1 7 (-90745389818229) true = box27919_7_gram27_right := by decide +kernel

private def box27919_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram27_left.bind (run row27919Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27919_7_gram28_run0 : Option (Grid 12) := box27919_7_gram28_run0Rows.map Grid.ofRows
private theorem box27919_7_gram28_run0_eq : (box27919_7_gram27_left.bind (run row27919Orientation.signs 2 0x54718271)) = box27919_7_gram28_run0 := by decide +kernel

private theorem box27919_7_gram28_run : box27919_7_gram27_left.bind (run row27919Orientation.signs 2 0x54718271) = box27919_7_gram28_run0 :=
  box27919_7_gram28_run0_eq

private def box27919_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram28_run0 0 0 3 7 (44346197587929) false).map Grid.toRows)
private def box27919_7_gram28_left : Option (Grid 12) := box27919_7_gram28_leftRows.map Grid.ofRows
private theorem box27919_7_gram28_left_eq : splitChild? row27919Orientation.signs box27919_7_gram28_run0 0 0 3 7 (44346197587929) false = box27919_7_gram28_left := by decide +kernel

private def box27919_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram28_run0 0 0 3 7 (44346197587929) true).map Grid.toRows)
private def box27919_7_gram28_right : Option (Grid 12) := box27919_7_gram28_rightRows.map Grid.ofRows
private theorem box27919_7_gram28_right_eq : splitChild? row27919Orientation.signs box27919_7_gram28_run0 0 0 3 7 (44346197587929) true = box27919_7_gram28_right := by decide +kernel

private def box27919_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783))).map Grid.toRows)
private def box27919_7_gram29_run0 : Option (Grid 12) := box27919_7_gram29_run0Rows.map Grid.ofRows
private theorem box27919_7_gram29_run0_eq : (box27919_7_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783)) = box27919_7_gram29_run0 := by decide +kernel

private theorem box27919_7_gram29_run : box27919_7_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783) = box27919_7_gram29_run0 :=
  box27919_7_gram29_run0_eq

private def box27919_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram29_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27919_7_gram29_left : Option (Grid 12) := box27919_7_gram29_leftRows.map Grid.ofRows
private theorem box27919_7_gram29_left_eq : splitChild? row27919Orientation.signs box27919_7_gram29_run0 0 0 1 7 (-102345187875804) false = box27919_7_gram29_left := by decide +kernel

private def box27919_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram29_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27919_7_gram29_right : Option (Grid 12) := box27919_7_gram29_rightRows.map Grid.ofRows
private theorem box27919_7_gram29_right_eq : splitChild? row27919Orientation.signs box27919_7_gram29_run0 0 0 1 7 (-102345187875804) true = box27919_7_gram29_right := by decide +kernel

private def box27919_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram29_left.bind (run row27919Orientation.signs 32 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574a1745273a73132a5a395a574a1745273a731a395a574a174a731a395a574a174a791a174a791a19491739753945353413270b287b175b7815471437182717031))).map Grid.toRows)
private def box27919_7_gram30_run0 : Option (Grid 12) := box27919_7_gram30_run0Rows.map Grid.ofRows
private theorem box27919_7_gram30_run0_eq : (box27919_7_gram29_left.bind (run row27919Orientation.signs 32 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574a1745273a73132a5a395a574a1745273a731a395a574a174a731a395a574a174a791a174a791a19491739753945353413270b287b175b7815471437182717031)) = box27919_7_gram30_run0 := by decide +kernel

private def box27919_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram30_run0.bind (run row27919Orientation.signs 32 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574))).map Grid.toRows)
private def box27919_7_gram30_run32 : Option (Grid 12) := box27919_7_gram30_run32Rows.map Grid.ofRows
private theorem box27919_7_gram30_run32_eq : (box27919_7_gram30_run0.bind (run row27919Orientation.signs 32 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574)) = box27919_7_gram30_run32 := by decide +kernel

private def box27919_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram30_run32.bind (run row27919Orientation.signs 12 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731))).map Grid.toRows)
private def box27919_7_gram30_run64 : Option (Grid 12) := box27919_7_gram30_run64Rows.map Grid.ofRows
private theorem box27919_7_gram30_run64_eq : (box27919_7_gram30_run32.bind (run row27919Orientation.signs 12 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731)) = box27919_7_gram30_run64 := by decide +kernel

private theorem box27919_7_gram30_run : box27919_7_gram29_left.bind (run row27919Orientation.signs 76 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574a1745273a73132a5a395a574a1745273a731a395a574a174a731a395a574a174a791a174a791a19491739753945353413270b287b175b7815471437182717031) = box27919_7_gram30_run64 :=
  run_from_eq row27919Orientation.signs 32 44 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574a1745273a73132a5a395a574a1745273a731a395a574a174a731a395a574a174a791a174a791a19491739753945353413270b287b175b7815471437182717031 box27919_7_gram30_run0_eq (run_from_eq row27919Orientation.signs 32 12 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574 box27919_7_gram30_run32_eq (box27919_7_gram30_run64_eq))

private def box27919_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram30_run64 0 0 3 7 (32746399530354) false).map Grid.toRows)
private def box27919_7_gram30_left : Option (Grid 12) := box27919_7_gram30_leftRows.map Grid.ofRows
private theorem box27919_7_gram30_left_eq : splitChild? row27919Orientation.signs box27919_7_gram30_run64 0 0 3 7 (32746399530354) false = box27919_7_gram30_left := by decide +kernel

private def box27919_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram30_run64 0 0 3 7 (32746399530354) true).map Grid.toRows)
private def box27919_7_gram30_right : Option (Grid 12) := box27919_7_gram30_rightRows.map Grid.ofRows
private theorem box27919_7_gram30_right_eq : splitChild? row27919Orientation.signs box27919_7_gram30_run64 0 0 3 7 (32746399530354) true = box27919_7_gram30_right := by decide +kernel

private def box27919_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram30_left.bind (run row27919Orientation.signs 12 0xa953a5b295a2a592a372ba62ba52a752a5323271a7312130))).map Grid.toRows)
private def box27919_7_gram31_run0 : Option (Grid 12) := box27919_7_gram31_run0Rows.map Grid.ofRows
private theorem box27919_7_gram31_run0_eq : (box27919_7_gram30_left.bind (run row27919Orientation.signs 12 0xa953a5b295a2a592a372ba62ba52a752a5323271a7312130)) = box27919_7_gram31_run0 := by decide +kernel

private theorem box27919_7_gram31_run : box27919_7_gram30_left.bind (run row27919Orientation.signs 12 0xa953a5b295a2a592a372ba62ba52a752a5323271a7312130) = box27919_7_gram31_run0 :=
  box27919_7_gram31_run0_eq

def box27919_7_gram31 : Tree 12 := .close 12 0xa953a5b295a2a592a372ba62ba52a752a5323271a7312130
private theorem box27919_7_gram31_checked : box27919_7_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram31_run (by decide +kernel)

private def box27919_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram30_right.bind (run row27919Orientation.signs 7 0x32a5a395a59395b2a352a5323270))).map Grid.toRows)
private def box27919_7_gram32_run0 : Option (Grid 12) := box27919_7_gram32_run0Rows.map Grid.ofRows
private theorem box27919_7_gram32_run0_eq : (box27919_7_gram30_right.bind (run row27919Orientation.signs 7 0x32a5a395a59395b2a352a5323270)) = box27919_7_gram32_run0 := by decide +kernel

private theorem box27919_7_gram32_run : box27919_7_gram30_right.bind (run row27919Orientation.signs 7 0x32a5a395a59395b2a352a5323270) = box27919_7_gram32_run0 :=
  box27919_7_gram32_run0_eq

def box27919_7_gram32 : Tree 12 := .close 7 0x32a5a395a59395b2a352a5323270
private theorem box27919_7_gram32_checked : box27919_7_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram32_run (by decide +kernel)

def box27919_7_gram30 : Tree 12 := .split 76 0xa2b9b2a692a532a5a395a574a59352739253ba62a352a731ba212130b2a632a5a395a574a1745273a352a731ba21213032a5a395a574a174a352a731a395a574a1745273a253a352a73132a5a395a574a174a731a395a574a1745273a73132a5a395a574a1745273a731a395a574a174a731a395a574a174a791a174a791a19491739753945353413270b287b175b7815471437182717031 3 7 (32746399530354) box27919_7_gram31 box27919_7_gram32
private theorem box27919_7_gram30_checked : box27919_7_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram30_run box27919_7_gram30_left_eq box27919_7_gram30_right_eq box27919_7_gram31_checked box27919_7_gram32_checked

private def box27919_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_7_gram33_run0 : Option (Grid 12) := box27919_7_gram33_run0Rows.map Grid.ofRows
private theorem box27919_7_gram33_run0_eq : (box27919_7_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_7_gram33_run0 := by decide +kernel

private theorem box27919_7_gram33_run : box27919_7_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_7_gram33_run0 :=
  box27919_7_gram33_run0_eq

private def box27919_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram33_run0 0 0 3 7 (32746399530354) false).map Grid.toRows)
private def box27919_7_gram33_left : Option (Grid 12) := box27919_7_gram33_leftRows.map Grid.ofRows
private theorem box27919_7_gram33_left_eq : splitChild? row27919Orientation.signs box27919_7_gram33_run0 0 0 3 7 (32746399530354) false = box27919_7_gram33_left := by decide +kernel

private def box27919_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram33_run0 0 0 3 7 (32746399530354) true).map Grid.toRows)
private def box27919_7_gram33_right : Option (Grid 12) := box27919_7_gram33_rightRows.map Grid.ofRows
private theorem box27919_7_gram33_right_eq : splitChild? row27919Orientation.signs box27919_7_gram33_run0 0 0 3 7 (32746399530354) true = box27919_7_gram33_right := by decide +kernel

private def box27919_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram33_left.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a27452739253a7914231327092b6b286a19452739173217397539453437170313270))).map Grid.toRows)
private def box27919_7_gram34_run0 : Option (Grid 12) := box27919_7_gram34_run0Rows.map Grid.ofRows
private theorem box27919_7_gram34_run0_eq : (box27919_7_gram33_left.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a27452739253a7914231327092b6b286a19452739173217397539453437170313270)) = box27919_7_gram34_run0 := by decide +kernel

private theorem box27919_7_gram34_run : box27919_7_gram33_left.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a27452739253a7914231327092b6b286a19452739173217397539453437170313270) = box27919_7_gram34_run0 :=
  box27919_7_gram34_run0_eq

def box27919_7_gram34 : Tree 12 := .close 21 0x52a992a5a295a574a27452739253a7914231327092b6b286a19452739173217397539453437170313270
private theorem box27919_7_gram34_checked : box27919_7_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram34_run (by decide +kernel)

private def box27919_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram33_right.bind (run row27919Orientation.signs 20 0xa593a352a532a231a321213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_7_gram35_run0 : Option (Grid 12) := box27919_7_gram35_run0Rows.map Grid.ofRows
private theorem box27919_7_gram35_run0_eq : (box27919_7_gram33_right.bind (run row27919Orientation.signs 20 0xa593a352a532a231a321213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_7_gram35_run0 := by decide +kernel

private theorem box27919_7_gram35_run : box27919_7_gram33_right.bind (run row27919Orientation.signs 20 0xa593a352a532a231a321213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_7_gram35_run0 :=
  box27919_7_gram35_run0_eq

def box27919_7_gram35 : Tree 12 := .close 20 0xa593a352a532a231a321213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_7_gram35_checked : box27919_7_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram35_run (by decide +kernel)

def box27919_7_gram33 : Tree 12 := .split 4 0x5341547143717031 3 7 (32746399530354) box27919_7_gram34 box27919_7_gram35
private theorem box27919_7_gram33_checked : box27919_7_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram33_run box27919_7_gram33_left_eq box27919_7_gram33_right_eq box27919_7_gram34_checked box27919_7_gram35_checked

def box27919_7_gram29 : Tree 12 := .split 5 0x94759753534143759783 1 7 (-102345187875804) box27919_7_gram30 box27919_7_gram33
private theorem box27919_7_gram29_checked : box27919_7_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram29_run box27919_7_gram29_left_eq box27919_7_gram29_right_eq box27919_7_gram30_checked box27919_7_gram33_checked

private def box27919_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram28_right.bind (run row27919Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27919_7_gram36_run0 : Option (Grid 12) := box27919_7_gram36_run0Rows.map Grid.ofRows
private theorem box27919_7_gram36_run0_eq : (box27919_7_gram28_right.bind (run row27919Orientation.signs 2 0x43755371)) = box27919_7_gram36_run0 := by decide +kernel

private theorem box27919_7_gram36_run : box27919_7_gram28_right.bind (run row27919Orientation.signs 2 0x43755371) = box27919_7_gram36_run0 :=
  box27919_7_gram36_run0_eq

private def box27919_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram36_run0 0 0 3 7 (55945995645504) false).map Grid.toRows)
private def box27919_7_gram36_left : Option (Grid 12) := box27919_7_gram36_leftRows.map Grid.ofRows
private theorem box27919_7_gram36_left_eq : splitChild? row27919Orientation.signs box27919_7_gram36_run0 0 0 3 7 (55945995645504) false = box27919_7_gram36_left := by decide +kernel

private def box27919_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram36_run0 0 0 3 7 (55945995645504) true).map Grid.toRows)
private def box27919_7_gram36_right : Option (Grid 12) := box27919_7_gram36_rightRows.map Grid.ofRows
private theorem box27919_7_gram36_right_eq : splitChild? row27919Orientation.signs box27919_7_gram36_run0 0 0 3 7 (55945995645504) true = box27919_7_gram36_right := by decide +kernel

private def box27919_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram36_left.bind (run row27919Orientation.signs 5 0x97538541534181734371))).map Grid.toRows)
private def box27919_7_gram37_run0 : Option (Grid 12) := box27919_7_gram37_run0Rows.map Grid.ofRows
private theorem box27919_7_gram37_run0_eq : (box27919_7_gram36_left.bind (run row27919Orientation.signs 5 0x97538541534181734371)) = box27919_7_gram37_run0 := by decide +kernel

private theorem box27919_7_gram37_run : box27919_7_gram36_left.bind (run row27919Orientation.signs 5 0x97538541534181734371) = box27919_7_gram37_run0 :=
  box27919_7_gram37_run0_eq

private def box27919_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram37_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27919_7_gram37_left : Option (Grid 12) := box27919_7_gram37_leftRows.map Grid.ofRows
private theorem box27919_7_gram37_left_eq : splitChild? row27919Orientation.signs box27919_7_gram37_run0 0 0 1 7 (-102345187875804) false = box27919_7_gram37_left := by decide +kernel

private def box27919_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram37_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27919_7_gram37_right : Option (Grid 12) := box27919_7_gram37_rightRows.map Grid.ofRows
private theorem box27919_7_gram37_right_eq : splitChild? row27919Orientation.signs box27919_7_gram37_run0 0 0 1 7 (-102345187875804) true = box27919_7_gram37_right := by decide +kernel

private def box27919_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram37_left.bind (run row27919Orientation.signs 32 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295a574a174a2539253a5436052a79140315287a3954375a394a574a1748573827391739073507397539453a79153413270a1949173945354714371827132717031))).map Grid.toRows)
private def box27919_7_gram38_run0 : Option (Grid 12) := box27919_7_gram38_run0Rows.map Grid.ofRows
private theorem box27919_7_gram38_run0_eq : (box27919_7_gram37_left.bind (run row27919Orientation.signs 32 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295a574a174a2539253a5436052a79140315287a3954375a394a574a1748573827391739073507397539453a79153413270a1949173945354714371827132717031)) = box27919_7_gram38_run0 := by decide +kernel

private def box27919_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram38_run0.bind (run row27919Orientation.signs 14 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295))).map Grid.toRows)
private def box27919_7_gram38_run32 : Option (Grid 12) := box27919_7_gram38_run32Rows.map Grid.ofRows
private theorem box27919_7_gram38_run32_eq : (box27919_7_gram38_run0.bind (run row27919Orientation.signs 14 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295)) = box27919_7_gram38_run32 := by decide +kernel

private theorem box27919_7_gram38_run : box27919_7_gram37_left.bind (run row27919Orientation.signs 46 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295a574a174a2539253a5436052a79140315287a3954375a394a574a1748573827391739073507397539453a79153413270a1949173945354714371827132717031) = box27919_7_gram38_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295a574a174a2539253a5436052a79140315287a3954375a394a574a1748573827391739073507397539453a79153413270a1949173945354714371827132717031 box27919_7_gram38_run0_eq (box27919_7_gram38_run32_eq)

def box27919_7_gram38 : Tree 12 := .close 46 0x52a992a5a574a793a593a352a590a740a543a062a352a031a395a295a574a174a2539253a5436052a79140315287a3954375a394a574a1748573827391739073507397539453a79153413270a1949173945354714371827132717031
private theorem box27919_7_gram38_checked : box27919_7_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram38_run (by decide +kernel)

private def box27919_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram37_right.bind (run row27919Orientation.signs 22 0x217552a3a593a352213032a5a395a574a791a174527391739753a79153413270a19491739453547143717031))).map Grid.toRows)
private def box27919_7_gram39_run0 : Option (Grid 12) := box27919_7_gram39_run0Rows.map Grid.ofRows
private theorem box27919_7_gram39_run0_eq : (box27919_7_gram37_right.bind (run row27919Orientation.signs 22 0x217552a3a593a352213032a5a395a574a791a174527391739753a79153413270a19491739453547143717031)) = box27919_7_gram39_run0 := by decide +kernel

private theorem box27919_7_gram39_run : box27919_7_gram37_right.bind (run row27919Orientation.signs 22 0x217552a3a593a352213032a5a395a574a791a174527391739753a79153413270a19491739453547143717031) = box27919_7_gram39_run0 :=
  box27919_7_gram39_run0_eq

def box27919_7_gram39 : Tree 12 := .close 22 0x217552a3a593a352213032a5a395a574a791a174527391739753a79153413270a19491739453547143717031
private theorem box27919_7_gram39_checked : box27919_7_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram39_run (by decide +kernel)

def box27919_7_gram37 : Tree 12 := .split 5 0x97538541534181734371 1 7 (-102345187875804) box27919_7_gram38 box27919_7_gram39
private theorem box27919_7_gram37_checked : box27919_7_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram37_run box27919_7_gram37_left_eq box27919_7_gram37_right_eq box27919_7_gram38_checked box27919_7_gram39_checked

private def box27919_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram36_right.bind (run row27919Orientation.signs 8 0x32102130321085412130321081733271))).map Grid.toRows)
private def box27919_7_gram40_run0 : Option (Grid 12) := box27919_7_gram40_run0Rows.map Grid.ofRows
private theorem box27919_7_gram40_run0_eq : (box27919_7_gram36_right.bind (run row27919Orientation.signs 8 0x32102130321085412130321081733271)) = box27919_7_gram40_run0 := by decide +kernel

private theorem box27919_7_gram40_run : box27919_7_gram36_right.bind (run row27919Orientation.signs 8 0x32102130321085412130321081733271) = box27919_7_gram40_run0 :=
  box27919_7_gram40_run0_eq

private def box27919_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram40_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27919_7_gram40_left : Option (Grid 12) := box27919_7_gram40_leftRows.map Grid.ofRows
private theorem box27919_7_gram40_left_eq : splitChild? row27919Orientation.signs box27919_7_gram40_run0 0 0 1 7 (-102345187875804) false = box27919_7_gram40_left := by decide +kernel

private def box27919_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram40_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27919_7_gram40_right : Option (Grid 12) := box27919_7_gram40_rightRows.map Grid.ofRows
private theorem box27919_7_gram40_right_eq : splitChild? row27919Orientation.signs box27919_7_gram40_run0 0 0 1 7 (-102345187875804) true = box27919_7_gram40_right := by decide +kernel

private def box27919_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram40_left.bind (run row27919Orientation.signs 32 0x52a9a593a543a352a590a053a543a0626052a031502121305287a395a295a5748273a2539253a543a791a54132105287a394a1948573827391739073507397539453854153412130321081732173847154714371827132717031))).map Grid.toRows)
private def box27919_7_gram41_run0 : Option (Grid 12) := box27919_7_gram41_run0Rows.map Grid.ofRows
private theorem box27919_7_gram41_run0_eq : (box27919_7_gram40_left.bind (run row27919Orientation.signs 32 0x52a9a593a543a352a590a053a543a0626052a031502121305287a395a295a5748273a2539253a543a791a54132105287a394a1948573827391739073507397539453854153412130321081732173847154714371827132717031)) = box27919_7_gram41_run0 := by decide +kernel

private def box27919_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram41_run0.bind (run row27919Orientation.signs 13 0x52a9a593a543a352a590a053a543a0626052a031502121305287))).map Grid.toRows)
private def box27919_7_gram41_run32 : Option (Grid 12) := box27919_7_gram41_run32Rows.map Grid.ofRows
private theorem box27919_7_gram41_run32_eq : (box27919_7_gram41_run0.bind (run row27919Orientation.signs 13 0x52a9a593a543a352a590a053a543a0626052a031502121305287)) = box27919_7_gram41_run32 := by decide +kernel

private theorem box27919_7_gram41_run : box27919_7_gram40_left.bind (run row27919Orientation.signs 45 0x52a9a593a543a352a590a053a543a0626052a031502121305287a395a295a5748273a2539253a543a791a54132105287a394a1948573827391739073507397539453854153412130321081732173847154714371827132717031) = box27919_7_gram41_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x52a9a593a543a352a590a053a543a0626052a031502121305287a395a295a5748273a2539253a543a791a54132105287a394a1948573827391739073507397539453854153412130321081732173847154714371827132717031 box27919_7_gram41_run0_eq (box27919_7_gram41_run32_eq)

def box27919_7_gram41 : Tree 12 := .close 45 0x52a9a593a543a352a590a053a543a0626052a031502121305287a395a295a5748273a2539253a543a791a54132105287a394a1948573827391739073507397539453854153412130321081732173847154714371827132717031
private theorem box27919_7_gram41_checked : box27919_7_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram41_run (by decide +kernel)

private def box27919_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram40_right.bind (run row27919Orientation.signs 16 0xa174a791a174a7915287a1948573827391739753945353413270547143717031))).map Grid.toRows)
private def box27919_7_gram42_run0 : Option (Grid 12) := box27919_7_gram42_run0Rows.map Grid.ofRows
private theorem box27919_7_gram42_run0_eq : (box27919_7_gram40_right.bind (run row27919Orientation.signs 16 0xa174a791a174a7915287a1948573827391739753945353413270547143717031)) = box27919_7_gram42_run0 := by decide +kernel

private theorem box27919_7_gram42_run : box27919_7_gram40_right.bind (run row27919Orientation.signs 16 0xa174a791a174a7915287a1948573827391739753945353413270547143717031) = box27919_7_gram42_run0 :=
  box27919_7_gram42_run0_eq

private def box27919_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram42_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27919_7_gram42_left : Option (Grid 12) := box27919_7_gram42_leftRows.map Grid.ofRows
private theorem box27919_7_gram42_left_eq : splitChild? row27919Orientation.signs box27919_7_gram42_run0 0 0 1 7 (-96545288847017) false = box27919_7_gram42_left := by decide +kernel

private def box27919_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram42_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27919_7_gram42_right : Option (Grid 12) := box27919_7_gram42_rightRows.map Grid.ofRows
private theorem box27919_7_gram42_right_eq : splitChild? row27919Orientation.signs box27919_7_gram42_run0 0 0 1 7 (-96545288847017) true = box27919_7_gram42_right := by decide +kernel

private def box27919_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram42_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a5939753a352534132705287a395a574a7915471437182717031))).map Grid.toRows)
private def box27919_7_gram43_run0 : Option (Grid 12) := box27919_7_gram43_run0Rows.map Grid.ofRows
private theorem box27919_7_gram43_run0_eq : (box27919_7_gram42_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a5939753a352534132705287a395a574a7915471437182717031)) = box27919_7_gram43_run0 := by decide +kernel

private theorem box27919_7_gram43_run : box27919_7_gram42_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a5939753a352534132705287a395a574a7915471437182717031) = box27919_7_gram43_run0 :=
  box27919_7_gram43_run0_eq

def box27919_7_gram43 : Tree 12 := .close 17 0x32a5a395a574a793a5939753a352534132705287a395a574a7915471437182717031
private theorem box27919_7_gram43_checked : box27919_7_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram43_run (by decide +kernel)

private def box27919_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram42_right.bind (run row27919Orientation.signs 17 0xa274a754a593a7534253a543a35253414231327032a5a395a574a791547143717031))).map Grid.toRows)
private def box27919_7_gram44_run0 : Option (Grid 12) := box27919_7_gram44_run0Rows.map Grid.ofRows
private theorem box27919_7_gram44_run0_eq : (box27919_7_gram42_right.bind (run row27919Orientation.signs 17 0xa274a754a593a7534253a543a35253414231327032a5a395a574a791547143717031)) = box27919_7_gram44_run0 := by decide +kernel

private theorem box27919_7_gram44_run : box27919_7_gram42_right.bind (run row27919Orientation.signs 17 0xa274a754a593a7534253a543a35253414231327032a5a395a574a791547143717031) = box27919_7_gram44_run0 :=
  box27919_7_gram44_run0_eq

def box27919_7_gram44 : Tree 12 := .close 17 0xa274a754a593a7534253a543a35253414231327032a5a395a574a791547143717031
private theorem box27919_7_gram44_checked : box27919_7_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram44_run (by decide +kernel)

def box27919_7_gram42 : Tree 12 := .split 16 0xa174a791a174a7915287a1948573827391739753945353413270547143717031 1 7 (-96545288847017) box27919_7_gram43 box27919_7_gram44
private theorem box27919_7_gram42_checked : box27919_7_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram42_run box27919_7_gram42_left_eq box27919_7_gram42_right_eq box27919_7_gram43_checked box27919_7_gram44_checked

def box27919_7_gram40 : Tree 12 := .split 8 0x32102130321085412130321081733271 1 7 (-102345187875804) box27919_7_gram41 box27919_7_gram42
private theorem box27919_7_gram40_checked : box27919_7_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram40_run box27919_7_gram40_left_eq box27919_7_gram40_right_eq box27919_7_gram41_checked box27919_7_gram42_checked

def box27919_7_gram36 : Tree 12 := .split 2 0x43755371 3 7 (55945995645504) box27919_7_gram37 box27919_7_gram40
private theorem box27919_7_gram36_checked : box27919_7_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram36_run box27919_7_gram36_left_eq box27919_7_gram36_right_eq box27919_7_gram37_checked box27919_7_gram40_checked

def box27919_7_gram28 : Tree 12 := .split 2 0x54718271 3 7 (44346197587929) box27919_7_gram29 box27919_7_gram36
private theorem box27919_7_gram28_checked : box27919_7_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram28_run box27919_7_gram28_left_eq box27919_7_gram28_right_eq box27919_7_gram29_checked box27919_7_gram36_checked

private def box27919_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram27_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_7_gram45_run0 : Option (Grid 12) := box27919_7_gram45_run0Rows.map Grid.ofRows
private theorem box27919_7_gram45_run0_eq : (box27919_7_gram27_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_7_gram45_run0 := by decide +kernel

private theorem box27919_7_gram45_run : box27919_7_gram27_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_7_gram45_run0 :=
  box27919_7_gram45_run0_eq

private def box27919_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_run0 0 0 3 7 (44346197587929) false).map Grid.toRows)
private def box27919_7_gram45_left : Option (Grid 12) := box27919_7_gram45_leftRows.map Grid.ofRows
private theorem box27919_7_gram45_left_eq : splitChild? row27919Orientation.signs box27919_7_gram45_run0 0 0 3 7 (44346197587929) false = box27919_7_gram45_left := by decide +kernel

private def box27919_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_run0 0 0 3 7 (44346197587929) true).map Grid.toRows)
private def box27919_7_gram45_right : Option (Grid 12) := box27919_7_gram45_rightRows.map Grid.ofRows
private theorem box27919_7_gram45_right_eq : splitChild? row27919Orientation.signs box27919_7_gram45_run0 0 0 3 7 (44346197587929) true = box27919_7_gram45_right := by decide +kernel

private theorem box27919_7_gram46_run : box27919_7_gram45_left.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram45_left :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram45_left

private def box27919_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_left 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27919_7_gram46_left : Option (Grid 12) := box27919_7_gram46_leftRows.map Grid.ofRows
private theorem box27919_7_gram46_left_eq : splitChild? row27919Orientation.signs box27919_7_gram45_left 0 0 1 7 (-79145591760654) false = box27919_7_gram46_left := by decide +kernel

private def box27919_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_left 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27919_7_gram46_right : Option (Grid 12) := box27919_7_gram46_rightRows.map Grid.ofRows
private theorem box27919_7_gram46_right_eq : splitChild? row27919Orientation.signs box27919_7_gram45_left 0 0 1 7 (-79145591760654) true = box27919_7_gram46_right := by decide +kernel

private def box27919_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram46_left.bind (run row27919Orientation.signs 2 0x50717031))).map Grid.toRows)
private def box27919_7_gram47_run0 : Option (Grid 12) := box27919_7_gram47_run0Rows.map Grid.ofRows
private theorem box27919_7_gram47_run0_eq : (box27919_7_gram46_left.bind (run row27919Orientation.signs 2 0x50717031)) = box27919_7_gram47_run0 := by decide +kernel

private theorem box27919_7_gram47_run : box27919_7_gram46_left.bind (run row27919Orientation.signs 2 0x50717031) = box27919_7_gram47_run0 :=
  box27919_7_gram47_run0_eq

private def box27919_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram47_run0 0 0 3 7 (32746399530354) false).map Grid.toRows)
private def box27919_7_gram47_left : Option (Grid 12) := box27919_7_gram47_leftRows.map Grid.ofRows
private theorem box27919_7_gram47_left_eq : splitChild? row27919Orientation.signs box27919_7_gram47_run0 0 0 3 7 (32746399530354) false = box27919_7_gram47_left := by decide +kernel

private def box27919_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram47_run0 0 0 3 7 (32746399530354) true).map Grid.toRows)
private def box27919_7_gram47_right : Option (Grid 12) := box27919_7_gram47_rightRows.map Grid.ofRows
private theorem box27919_7_gram47_right_eq : splitChild? row27919Orientation.signs box27919_7_gram47_run0 0 0 3 7 (32746399530354) true = box27919_7_gram47_right := by decide +kernel

private def box27919_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram47_left.bind (run row27919Orientation.signs 1 0x9450))).map Grid.toRows)
private def box27919_7_gram48_run0 : Option (Grid 12) := box27919_7_gram48_run0Rows.map Grid.ofRows
private theorem box27919_7_gram48_run0_eq : (box27919_7_gram47_left.bind (run row27919Orientation.signs 1 0x9450)) = box27919_7_gram48_run0 := by decide +kernel

private theorem box27919_7_gram48_run : box27919_7_gram47_left.bind (run row27919Orientation.signs 1 0x9450) = box27919_7_gram48_run0 :=
  box27919_7_gram48_run0_eq

private def box27919_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram48_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram48_left : Option (Grid 12) := box27919_7_gram48_leftRows.map Grid.ofRows
private theorem box27919_7_gram48_left_eq : splitChild? row27919Orientation.signs box27919_7_gram48_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram48_left := by decide +kernel

private def box27919_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram48_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram48_right : Option (Grid 12) := box27919_7_gram48_rightRows.map Grid.ofRows
private theorem box27919_7_gram48_right_eq : splitChild? row27919Orientation.signs box27919_7_gram48_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram48_right := by decide +kernel

private def box27919_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram48_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram49_run0 : Option (Grid 12) := box27919_7_gram49_run0Rows.map Grid.ofRows
private theorem box27919_7_gram49_run0_eq : (box27919_7_gram48_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031)) = box27919_7_gram49_run0 := by decide +kernel

private theorem box27919_7_gram49_run : box27919_7_gram48_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031) = box27919_7_gram49_run0 :=
  box27919_7_gram49_run0_eq

def box27919_7_gram49 : Tree 12 := .close 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_7_gram49_checked : box27919_7_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram49_run (by decide +kernel)

private def box27919_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram48_right.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram50_run0 : Option (Grid 12) := box27919_7_gram50_run0Rows.map Grid.ofRows
private theorem box27919_7_gram50_run0_eq : (box27919_7_gram48_right.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031)) = box27919_7_gram50_run0 := by decide +kernel

private theorem box27919_7_gram50_run : box27919_7_gram48_right.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031) = box27919_7_gram50_run0 :=
  box27919_7_gram50_run0_eq

def box27919_7_gram50 : Tree 12 := .close 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_7_gram50_checked : box27919_7_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram50_run (by decide +kernel)

def box27919_7_gram48 : Tree 12 := .split 1 0x9450 1 7 (-84945490789442) box27919_7_gram49 box27919_7_gram50
private theorem box27919_7_gram48_checked : box27919_7_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram48_run box27919_7_gram48_left_eq box27919_7_gram48_right_eq box27919_7_gram49_checked box27919_7_gram50_checked

private def box27919_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram47_right.bind (run row27919Orientation.signs 2 0x32709450))).map Grid.toRows)
private def box27919_7_gram51_run0 : Option (Grid 12) := box27919_7_gram51_run0Rows.map Grid.ofRows
private theorem box27919_7_gram51_run0_eq : (box27919_7_gram47_right.bind (run row27919Orientation.signs 2 0x32709450)) = box27919_7_gram51_run0 := by decide +kernel

private theorem box27919_7_gram51_run : box27919_7_gram47_right.bind (run row27919Orientation.signs 2 0x32709450) = box27919_7_gram51_run0 :=
  box27919_7_gram51_run0_eq

private def box27919_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram51_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram51_left : Option (Grid 12) := box27919_7_gram51_leftRows.map Grid.ofRows
private theorem box27919_7_gram51_left_eq : splitChild? row27919Orientation.signs box27919_7_gram51_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram51_left := by decide +kernel

private def box27919_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram51_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram51_right : Option (Grid 12) := box27919_7_gram51_rightRows.map Grid.ofRows
private theorem box27919_7_gram51_right_eq : splitChild? row27919Orientation.signs box27919_7_gram51_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram51_right := by decide +kernel

private def box27919_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram51_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram52_run0 : Option (Grid 12) := box27919_7_gram52_run0Rows.map Grid.ofRows
private theorem box27919_7_gram52_run0_eq : (box27919_7_gram51_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031)) = box27919_7_gram52_run0 := by decide +kernel

private theorem box27919_7_gram52_run : box27919_7_gram51_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031) = box27919_7_gram52_run0 :=
  box27919_7_gram52_run0_eq

def box27919_7_gram52 : Tree 12 := .close 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_7_gram52_checked : box27919_7_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram52_run (by decide +kernel)

private def box27919_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram51_right.bind (run row27919Orientation.signs 19 0x92a5a295a574a2749253a791534142313270a194527391732173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram53_run0 : Option (Grid 12) := box27919_7_gram53_run0Rows.map Grid.ofRows
private theorem box27919_7_gram53_run0_eq : (box27919_7_gram51_right.bind (run row27919Orientation.signs 19 0x92a5a295a574a2749253a791534142313270a194527391732173975394535471537143717031)) = box27919_7_gram53_run0 := by decide +kernel

private theorem box27919_7_gram53_run : box27919_7_gram51_right.bind (run row27919Orientation.signs 19 0x92a5a295a574a2749253a791534142313270a194527391732173975394535471537143717031) = box27919_7_gram53_run0 :=
  box27919_7_gram53_run0_eq

def box27919_7_gram53 : Tree 12 := .close 19 0x92a5a295a574a2749253a791534142313270a194527391732173975394535471537143717031
private theorem box27919_7_gram53_checked : box27919_7_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram53_run (by decide +kernel)

def box27919_7_gram51 : Tree 12 := .split 2 0x32709450 1 7 (-84945490789442) box27919_7_gram52 box27919_7_gram53
private theorem box27919_7_gram51_checked : box27919_7_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram51_run box27919_7_gram51_left_eq box27919_7_gram51_right_eq box27919_7_gram52_checked box27919_7_gram53_checked

def box27919_7_gram47 : Tree 12 := .split 2 0x50717031 3 7 (32746399530354) box27919_7_gram48 box27919_7_gram51
private theorem box27919_7_gram47_checked : box27919_7_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram47_run box27919_7_gram47_left_eq box27919_7_gram47_right_eq box27919_7_gram48_checked box27919_7_gram51_checked

private def box27919_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram46_right.bind (run row27919Orientation.signs 6 0x5341a5745471437150717031))).map Grid.toRows)
private def box27919_7_gram54_run0 : Option (Grid 12) := box27919_7_gram54_run0Rows.map Grid.ofRows
private theorem box27919_7_gram54_run0_eq : (box27919_7_gram46_right.bind (run row27919Orientation.signs 6 0x5341a5745471437150717031)) = box27919_7_gram54_run0 := by decide +kernel

private theorem box27919_7_gram54_run : box27919_7_gram46_right.bind (run row27919Orientation.signs 6 0x5341a5745471437150717031) = box27919_7_gram54_run0 :=
  box27919_7_gram54_run0_eq

private def box27919_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram54_run0 0 0 3 7 (32746399530354) false).map Grid.toRows)
private def box27919_7_gram54_left : Option (Grid 12) := box27919_7_gram54_leftRows.map Grid.ofRows
private theorem box27919_7_gram54_left_eq : splitChild? row27919Orientation.signs box27919_7_gram54_run0 0 0 3 7 (32746399530354) false = box27919_7_gram54_left := by decide +kernel

private def box27919_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram54_run0 0 0 3 7 (32746399530354) true).map Grid.toRows)
private def box27919_7_gram54_right : Option (Grid 12) := box27919_7_gram54_rightRows.map Grid.ofRows
private theorem box27919_7_gram54_right_eq : splitChild? row27919Orientation.signs box27919_7_gram54_run0 0 0 3 7 (32746399530354) true = box27919_7_gram54_right := by decide +kernel

private def box27919_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram54_left.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b475967382735273b1527632325063b9b3876387b785975390537652b352b7819681857184715341504140316184987385738473527391738173217380739753437170313270))).map Grid.toRows)
private def box27919_7_gram55_run0 : Option (Grid 12) := box27919_7_gram55_run0Rows.map Grid.ofRows
private theorem box27919_7_gram55_run0_eq : (box27919_7_gram54_left.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b475967382735273b1527632325063b9b3876387b785975390537652b352b7819681857184715341504140316184987385738473527391738173217380739753437170313270)) = box27919_7_gram55_run0 := by decide +kernel

private def box27919_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram55_run0.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b47596738273))).map Grid.toRows)
private def box27919_7_gram55_run32 : Option (Grid 12) := box27919_7_gram55_run32Rows.map Grid.ofRows
private theorem box27919_7_gram55_run32_eq : (box27919_7_gram55_run0.bind (run row27919Orientation.signs 32 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b47596738273)) = box27919_7_gram55_run32 := by decide +kernel

private def box27919_7_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram55_run32.bind (run row27919Orientation.signs 11 0x312032a5a395a574a764a793a592a35297326481a590))).map Grid.toRows)
private def box27919_7_gram55_run64 : Option (Grid 12) := box27919_7_gram55_run64Rows.map Grid.ofRows
private theorem box27919_7_gram55_run64_eq : (box27919_7_gram55_run32.bind (run row27919Orientation.signs 11 0x312032a5a395a574a764a793a592a35297326481a590)) = box27919_7_gram55_run64 := by decide +kernel

private theorem box27919_7_gram55_run : box27919_7_gram54_left.bind (run row27919Orientation.signs 75 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b475967382735273b1527632325063b9b3876387b785975390537652b352b7819681857184715341504140316184987385738473527391738173217380739753437170313270) = box27919_7_gram55_run64 :=
  run_from_eq row27919Orientation.signs 32 43 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b475967382735273b1527632325063b9b3876387b785975390537652b352b7819681857184715341504140316184987385738473527391738173217380739753437170313270 box27919_7_gram55_run0_eq (run_from_eq row27919Orientation.signs 32 11 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b47596738273 box27919_7_gram55_run32_eq (box27919_7_gram55_run64_eq))

def box27919_7_gram55 : Tree 12 := .close 75 0x312032a5a395a574a764a793a592a35297326481a590325092a6a276a07696735273617360739253a562a0627632325063976387a27665735273607360b2763263976387b287b0847632b78132506397b475967382735273b1527632325063b9b3876387b785975390537652b352b7819681857184715341504140316184987385738473527391738173217380739753437170313270
private theorem box27919_7_gram55_checked : box27919_7_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram55_run (by decide +kernel)

private def box27919_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram54_right.bind (run row27919Orientation.signs 1 0x9450))).map Grid.toRows)
private def box27919_7_gram56_run0 : Option (Grid 12) := box27919_7_gram56_run0Rows.map Grid.ofRows
private theorem box27919_7_gram56_run0_eq : (box27919_7_gram54_right.bind (run row27919Orientation.signs 1 0x9450)) = box27919_7_gram56_run0 := by decide +kernel

private theorem box27919_7_gram56_run : box27919_7_gram54_right.bind (run row27919Orientation.signs 1 0x9450) = box27919_7_gram56_run0 :=
  box27919_7_gram56_run0_eq

private def box27919_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram56_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram56_left : Option (Grid 12) := box27919_7_gram56_leftRows.map Grid.ofRows
private theorem box27919_7_gram56_left_eq : splitChild? row27919Orientation.signs box27919_7_gram56_run0 0 0 1 7 (-73345692731867) false = box27919_7_gram56_left := by decide +kernel

private def box27919_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram56_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram56_right : Option (Grid 12) := box27919_7_gram56_rightRows.map Grid.ofRows
private theorem box27919_7_gram56_right_eq : splitChild? row27919Orientation.signs box27919_7_gram56_run0 0 0 1 7 (-73345692731867) true = box27919_7_gram56_right := by decide +kernel

private def box27919_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram56_left.bind (run row27919Orientation.signs 27 0x432042a992a532a5a395a295a574a2749253a791423192b6a194b283827352739173217397539453b352534140313270547143717031))).map Grid.toRows)
private def box27919_7_gram57_run0 : Option (Grid 12) := box27919_7_gram57_run0Rows.map Grid.ofRows
private theorem box27919_7_gram57_run0_eq : (box27919_7_gram56_left.bind (run row27919Orientation.signs 27 0x432042a992a532a5a395a295a574a2749253a791423192b6a194b283827352739173217397539453b352534140313270547143717031)) = box27919_7_gram57_run0 := by decide +kernel

private theorem box27919_7_gram57_run : box27919_7_gram56_left.bind (run row27919Orientation.signs 27 0x432042a992a532a5a395a295a574a2749253a791423192b6a194b283827352739173217397539453b352534140313270547143717031) = box27919_7_gram57_run0 :=
  box27919_7_gram57_run0_eq

def box27919_7_gram57 : Tree 12 := .close 27 0x432042a992a532a5a395a295a574a2749253a791423192b6a194b283827352739173217397539453b352534140313270547143717031
private theorem box27919_7_gram57_checked : box27919_7_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram57_run (by decide +kernel)

private def box27919_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram56_right.bind (run row27919Orientation.signs 28 0x21a5217552a4a574a274a174a754a793a593a35242313250a57452732173a7915341504140313270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram58_run0 : Option (Grid 12) := box27919_7_gram58_run0Rows.map Grid.ofRows
private theorem box27919_7_gram58_run0_eq : (box27919_7_gram56_right.bind (run row27919Orientation.signs 28 0x21a5217552a4a574a274a174a754a793a593a35242313250a57452732173a7915341504140313270a1949173975394535471537143717031)) = box27919_7_gram58_run0 := by decide +kernel

private theorem box27919_7_gram58_run : box27919_7_gram56_right.bind (run row27919Orientation.signs 28 0x21a5217552a4a574a274a174a754a793a593a35242313250a57452732173a7915341504140313270a1949173975394535471537143717031) = box27919_7_gram58_run0 :=
  box27919_7_gram58_run0_eq

def box27919_7_gram58 : Tree 12 := .close 28 0x21a5217552a4a574a274a174a754a793a593a35242313250a57452732173a7915341504140313270a1949173975394535471537143717031
private theorem box27919_7_gram58_checked : box27919_7_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram58_run (by decide +kernel)

def box27919_7_gram56 : Tree 12 := .split 1 0x9450 1 7 (-73345692731867) box27919_7_gram57 box27919_7_gram58
private theorem box27919_7_gram56_checked : box27919_7_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram56_run box27919_7_gram56_left_eq box27919_7_gram56_right_eq box27919_7_gram57_checked box27919_7_gram58_checked

def box27919_7_gram54 : Tree 12 := .split 6 0x5341a5745471437150717031 3 7 (32746399530354) box27919_7_gram55 box27919_7_gram56
private theorem box27919_7_gram54_checked : box27919_7_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram54_run box27919_7_gram54_left_eq box27919_7_gram54_right_eq box27919_7_gram55_checked box27919_7_gram56_checked

def box27919_7_gram46 : Tree 12 := .split 0 0x0 1 7 (-79145591760654) box27919_7_gram47 box27919_7_gram54
private theorem box27919_7_gram46_checked : box27919_7_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram46_run box27919_7_gram46_left_eq box27919_7_gram46_right_eq box27919_7_gram47_checked box27919_7_gram54_checked

private theorem box27919_7_gram59_run : box27919_7_gram45_right.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram45_right :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram45_right

private def box27919_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_right 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27919_7_gram59_left : Option (Grid 12) := box27919_7_gram59_leftRows.map Grid.ofRows
private theorem box27919_7_gram59_left_eq : splitChild? row27919Orientation.signs box27919_7_gram45_right 0 0 1 7 (-79145591760654) false = box27919_7_gram59_left := by decide +kernel

private def box27919_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram45_right 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27919_7_gram59_right : Option (Grid 12) := box27919_7_gram59_rightRows.map Grid.ofRows
private theorem box27919_7_gram59_right_eq : splitChild? row27919Orientation.signs box27919_7_gram45_right 0 0 1 7 (-79145591760654) true = box27919_7_gram59_right := by decide +kernel

private def box27919_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram59_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_7_gram60_run0 : Option (Grid 12) := box27919_7_gram60_run0Rows.map Grid.ofRows
private theorem box27919_7_gram60_run0_eq : (box27919_7_gram59_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_7_gram60_run0 := by decide +kernel

private theorem box27919_7_gram60_run : box27919_7_gram59_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_7_gram60_run0 :=
  box27919_7_gram60_run0_eq

private def box27919_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram60_run0 0 0 3 7 (55945995645504) false).map Grid.toRows)
private def box27919_7_gram60_left : Option (Grid 12) := box27919_7_gram60_leftRows.map Grid.ofRows
private theorem box27919_7_gram60_left_eq : splitChild? row27919Orientation.signs box27919_7_gram60_run0 0 0 3 7 (55945995645504) false = box27919_7_gram60_left := by decide +kernel

private def box27919_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram60_run0 0 0 3 7 (55945995645504) true).map Grid.toRows)
private def box27919_7_gram60_right : Option (Grid 12) := box27919_7_gram60_rightRows.map Grid.ofRows
private theorem box27919_7_gram60_right_eq : splitChild? row27919Orientation.signs box27919_7_gram60_run0 0 0 3 7 (55945995645504) true = box27919_7_gram60_right := by decide +kernel

private def box27919_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram60_left.bind (run row27919Orientation.signs 7 0x5273217397535341327043717031))).map Grid.toRows)
private def box27919_7_gram61_run0 : Option (Grid 12) := box27919_7_gram61_run0Rows.map Grid.ofRows
private theorem box27919_7_gram61_run0_eq : (box27919_7_gram60_left.bind (run row27919Orientation.signs 7 0x5273217397535341327043717031)) = box27919_7_gram61_run0 := by decide +kernel

private theorem box27919_7_gram61_run : box27919_7_gram60_left.bind (run row27919Orientation.signs 7 0x5273217397535341327043717031) = box27919_7_gram61_run0 :=
  box27919_7_gram61_run0_eq

private def box27919_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram61_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram61_left : Option (Grid 12) := box27919_7_gram61_leftRows.map Grid.ofRows
private theorem box27919_7_gram61_left_eq : splitChild? row27919Orientation.signs box27919_7_gram61_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram61_left := by decide +kernel

private def box27919_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram61_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram61_right : Option (Grid 12) := box27919_7_gram61_rightRows.map Grid.ofRows
private theorem box27919_7_gram61_right_eq : splitChild? row27919Orientation.signs box27919_7_gram61_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram61_right := by decide +kernel

private def box27919_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram61_left.bind (run row27919Orientation.signs 17 0x52a992a5a295a574a27452739253a791534142313270a19491739453547143717031))).map Grid.toRows)
private def box27919_7_gram62_run0 : Option (Grid 12) := box27919_7_gram62_run0Rows.map Grid.ofRows
private theorem box27919_7_gram62_run0_eq : (box27919_7_gram61_left.bind (run row27919Orientation.signs 17 0x52a992a5a295a574a27452739253a791534142313270a19491739453547143717031)) = box27919_7_gram62_run0 := by decide +kernel

private theorem box27919_7_gram62_run : box27919_7_gram61_left.bind (run row27919Orientation.signs 17 0x52a992a5a295a574a27452739253a791534142313270a19491739453547143717031) = box27919_7_gram62_run0 :=
  box27919_7_gram62_run0_eq

def box27919_7_gram62 : Tree 12 := .close 17 0x52a992a5a295a574a27452739253a791534142313270a19491739453547143717031
private theorem box27919_7_gram62_checked : box27919_7_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram62_run (by decide +kernel)

private def box27919_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram61_right.bind (run row27919Orientation.signs 15 0x52a9a295a574a2749253a791534142313270a19491739453547143717031))).map Grid.toRows)
private def box27919_7_gram63_run0 : Option (Grid 12) := box27919_7_gram63_run0Rows.map Grid.ofRows
private theorem box27919_7_gram63_run0_eq : (box27919_7_gram61_right.bind (run row27919Orientation.signs 15 0x52a9a295a574a2749253a791534142313270a19491739453547143717031)) = box27919_7_gram63_run0 := by decide +kernel

private theorem box27919_7_gram63_run : box27919_7_gram61_right.bind (run row27919Orientation.signs 15 0x52a9a295a574a2749253a791534142313270a19491739453547143717031) = box27919_7_gram63_run0 :=
  box27919_7_gram63_run0_eq

def box27919_7_gram63 : Tree 12 := .close 15 0x52a9a295a574a2749253a791534142313270a19491739453547143717031
private theorem box27919_7_gram63_checked : box27919_7_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram63_run (by decide +kernel)

def box27919_7_gram61 : Tree 12 := .split 7 0x5273217397535341327043717031 1 7 (-84945490789442) box27919_7_gram62 box27919_7_gram63
private theorem box27919_7_gram61_checked : box27919_7_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram61_run box27919_7_gram61_left_eq box27919_7_gram61_right_eq box27919_7_gram62_checked box27919_7_gram63_checked

private def box27919_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram60_right.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_7_gram64_run0 : Option (Grid 12) := box27919_7_gram64_run0Rows.map Grid.ofRows
private theorem box27919_7_gram64_run0_eq : (box27919_7_gram60_right.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_7_gram64_run0 := by decide +kernel

private theorem box27919_7_gram64_run : box27919_7_gram60_right.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_7_gram64_run0 :=
  box27919_7_gram64_run0_eq

private def box27919_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram64_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram64_left : Option (Grid 12) := box27919_7_gram64_leftRows.map Grid.ofRows
private theorem box27919_7_gram64_left_eq : splitChild? row27919Orientation.signs box27919_7_gram64_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram64_left := by decide +kernel

private def box27919_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram64_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram64_right : Option (Grid 12) := box27919_7_gram64_rightRows.map Grid.ofRows
private theorem box27919_7_gram64_right_eq : splitChild? row27919Orientation.signs box27919_7_gram64_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram64_right := by decide +kernel

private def box27919_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram64_left.bind (run row27919Orientation.signs 17 0x52a3a593a352a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram65_run0 : Option (Grid 12) := box27919_7_gram65_run0Rows.map Grid.ofRows
private theorem box27919_7_gram65_run0_eq : (box27919_7_gram64_left.bind (run row27919Orientation.signs 17 0x52a3a593a352a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_7_gram65_run0 := by decide +kernel

private theorem box27919_7_gram65_run : box27919_7_gram64_left.bind (run row27919Orientation.signs 17 0x52a3a593a352a395a5745273a79153413270a1949173975394535471537143717031) = box27919_7_gram65_run0 :=
  box27919_7_gram65_run0_eq

def box27919_7_gram65 : Tree 12 := .close 17 0x52a3a593a352a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_7_gram65_checked : box27919_7_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram65_run (by decide +kernel)

private def box27919_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram64_right.bind (run row27919Orientation.signs 19 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a19491739453547143717031))).map Grid.toRows)
private def box27919_7_gram66_run0 : Option (Grid 12) := box27919_7_gram66_run0Rows.map Grid.ofRows
private theorem box27919_7_gram66_run0_eq : (box27919_7_gram64_right.bind (run row27919Orientation.signs 19 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a19491739453547143717031)) = box27919_7_gram66_run0 := by decide +kernel

private theorem box27919_7_gram66_run : box27919_7_gram64_right.bind (run row27919Orientation.signs 19 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a19491739453547143717031) = box27919_7_gram66_run0 :=
  box27919_7_gram66_run0_eq

def box27919_7_gram66 : Tree 12 := .close 19 0x52a3a5935273a253a543a35232a5a395a5745273a79153413270a19491739453547143717031
private theorem box27919_7_gram66_checked : box27919_7_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram66_run (by decide +kernel)

def box27919_7_gram64 : Tree 12 := .split 3 0x975353414371 1 7 (-84945490789442) box27919_7_gram65 box27919_7_gram66
private theorem box27919_7_gram64_checked : box27919_7_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram64_run box27919_7_gram64_left_eq box27919_7_gram64_right_eq box27919_7_gram65_checked box27919_7_gram66_checked

def box27919_7_gram60 : Tree 12 := .split 1 0x5471 3 7 (55945995645504) box27919_7_gram61 box27919_7_gram64
private theorem box27919_7_gram60_checked : box27919_7_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram60_run box27919_7_gram60_left_eq box27919_7_gram60_right_eq box27919_7_gram61_checked box27919_7_gram64_checked

private theorem box27919_7_gram67_run : box27919_7_gram59_right.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram59_right :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram59_right

private def box27919_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram59_right 0 0 3 7 (55945995645504) false).map Grid.toRows)
private def box27919_7_gram67_left : Option (Grid 12) := box27919_7_gram67_leftRows.map Grid.ofRows
private theorem box27919_7_gram67_left_eq : splitChild? row27919Orientation.signs box27919_7_gram59_right 0 0 3 7 (55945995645504) false = box27919_7_gram67_left := by decide +kernel

private def box27919_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram59_right 0 0 3 7 (55945995645504) true).map Grid.toRows)
private def box27919_7_gram67_right : Option (Grid 12) := box27919_7_gram67_rightRows.map Grid.ofRows
private theorem box27919_7_gram67_right_eq : splitChild? row27919Orientation.signs box27919_7_gram59_right 0 0 3 7 (55945995645504) true = box27919_7_gram67_right := by decide +kernel

private def box27919_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_7_gram68_run0 : Option (Grid 12) := box27919_7_gram68_run0Rows.map Grid.ofRows
private theorem box27919_7_gram68_run0_eq : (box27919_7_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_7_gram68_run0 := by decide +kernel

private theorem box27919_7_gram68_run : box27919_7_gram67_left.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_7_gram68_run0 :=
  box27919_7_gram68_run0_eq

private def box27919_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram68_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram68_left : Option (Grid 12) := box27919_7_gram68_leftRows.map Grid.ofRows
private theorem box27919_7_gram68_left_eq : splitChild? row27919Orientation.signs box27919_7_gram68_run0 0 0 1 7 (-73345692731867) false = box27919_7_gram68_left := by decide +kernel

private def box27919_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram68_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram68_right : Option (Grid 12) := box27919_7_gram68_rightRows.map Grid.ofRows
private theorem box27919_7_gram68_right_eq : splitChild? row27919Orientation.signs box27919_7_gram68_run0 0 0 1 7 (-73345692731867) true = box27919_7_gram68_right := by decide +kernel

private def box27919_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram68_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031))).map Grid.toRows)
private def box27919_7_gram69_run0 : Option (Grid 12) := box27919_7_gram69_run0Rows.map Grid.ofRows
private theorem box27919_7_gram69_run0_eq : (box27919_7_gram68_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031)) = box27919_7_gram69_run0 := by decide +kernel

private theorem box27919_7_gram69_run : box27919_7_gram68_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031) = box27919_7_gram69_run0 :=
  box27919_7_gram69_run0_eq

def box27919_7_gram69 : Tree 12 := .close 18 0x32a5a395a574a793a593a352a5745273a7915341327091739753a1435471537143717031
private theorem box27919_7_gram69_checked : box27919_7_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram69_run (by decide +kernel)

private def box27919_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram68_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031))).map Grid.toRows)
private def box27919_7_gram70_run0 : Option (Grid 12) := box27919_7_gram70_run0Rows.map Grid.ofRows
private theorem box27919_7_gram70_run0_eq : (box27919_7_gram68_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031)) = box27919_7_gram70_run0 := by decide +kernel

private theorem box27919_7_gram70_run : box27919_7_gram68_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031) = box27919_7_gram70_run0 :=
  box27919_7_gram70_run0_eq

def box27919_7_gram70 : Tree 12 := .close 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031
private theorem box27919_7_gram70_checked : box27919_7_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram70_run (by decide +kernel)

def box27919_7_gram68 : Tree 12 := .split 3 0x975353414371 1 7 (-73345692731867) box27919_7_gram69 box27919_7_gram70
private theorem box27919_7_gram68_checked : box27919_7_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram68_run box27919_7_gram68_left_eq box27919_7_gram68_right_eq box27919_7_gram69_checked box27919_7_gram70_checked

private theorem box27919_7_gram71_run : box27919_7_gram67_right.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram67_right :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram67_right

private def box27919_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram67_right 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram71_left : Option (Grid 12) := box27919_7_gram71_leftRows.map Grid.ofRows
private theorem box27919_7_gram71_left_eq : splitChild? row27919Orientation.signs box27919_7_gram67_right 0 0 1 7 (-73345692731867) false = box27919_7_gram71_left := by decide +kernel

private def box27919_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram67_right 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram71_right : Option (Grid 12) := box27919_7_gram71_rightRows.map Grid.ofRows
private theorem box27919_7_gram71_right_eq : splitChild? row27919Orientation.signs box27919_7_gram67_right 0 0 1 7 (-73345692731867) true = box27919_7_gram71_right := by decide +kernel

private def box27919_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram71_left.bind (run row27919Orientation.signs 26 0xa354a593a352a231213032a5a395a574a174a793a593a352a57452739753a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_7_gram72_run0 : Option (Grid 12) := box27919_7_gram72_run0Rows.map Grid.ofRows
private theorem box27919_7_gram72_run0_eq : (box27919_7_gram71_left.bind (run row27919Orientation.signs 26 0xa354a593a352a231213032a5a395a574a174a793a593a352a57452739753a79153413270a1949173975394535471537143717031)) = box27919_7_gram72_run0 := by decide +kernel

private theorem box27919_7_gram72_run : box27919_7_gram71_left.bind (run row27919Orientation.signs 26 0xa354a593a352a231213032a5a395a574a174a793a593a352a57452739753a79153413270a1949173975394535471537143717031) = box27919_7_gram72_run0 :=
  box27919_7_gram72_run0_eq

def box27919_7_gram72 : Tree 12 := .close 26 0xa354a593a352a231213032a5a395a574a174a793a593a352a57452739753a79153413270a1949173975394535471537143717031
private theorem box27919_7_gram72_checked : box27919_7_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram72_run (by decide +kernel)

private def box27919_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram71_right.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_7_gram73_run0 : Option (Grid 12) := box27919_7_gram73_run0Rows.map Grid.ofRows
private theorem box27919_7_gram73_run0_eq : (box27919_7_gram71_right.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_7_gram73_run0 := by decide +kernel

private theorem box27919_7_gram73_run : box27919_7_gram71_right.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_7_gram73_run0 :=
  box27919_7_gram73_run0_eq

private def box27919_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram73_run0 0 0 3 7 (61745894674291) false).map Grid.toRows)
private def box27919_7_gram73_left : Option (Grid 12) := box27919_7_gram73_leftRows.map Grid.ofRows
private theorem box27919_7_gram73_left_eq : splitChild? row27919Orientation.signs box27919_7_gram73_run0 0 0 3 7 (61745894674291) false = box27919_7_gram73_left := by decide +kernel

private def box27919_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram73_run0 0 0 3 7 (61745894674291) true).map Grid.toRows)
private def box27919_7_gram73_right : Option (Grid 12) := box27919_7_gram73_rightRows.map Grid.ofRows
private theorem box27919_7_gram73_right_eq : splitChild? row27919Orientation.signs box27919_7_gram73_run0 0 0 3 7 (61745894674291) true = box27919_7_gram73_right := by decide +kernel

private def box27919_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram73_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a791534142313270a19452739173217397539453437170313270))).map Grid.toRows)
private def box27919_7_gram74_run0 : Option (Grid 12) := box27919_7_gram74_run0Rows.map Grid.ofRows
private theorem box27919_7_gram74_run0_eq : (box27919_7_gram73_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a791534142313270a19452739173217397539453437170313270)) = box27919_7_gram74_run0 := by decide +kernel

private theorem box27919_7_gram74_run : box27919_7_gram73_left.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a791534142313270a19452739173217397539453437170313270) = box27919_7_gram74_run0 :=
  box27919_7_gram74_run0_eq

def box27919_7_gram74 : Tree 12 := .close 18 0x92a5a295a574a2749253a791534142313270a19452739173217397539453437170313270
private theorem box27919_7_gram74_checked : box27919_7_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram74_run (by decide +kernel)

private def box27919_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram73_right.bind (run row27919Orientation.signs 14 0x732032a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_7_gram75_run0 : Option (Grid 12) := box27919_7_gram75_run0Rows.map Grid.ofRows
private theorem box27919_7_gram75_run0_eq : (box27919_7_gram73_right.bind (run row27919Orientation.signs 14 0x732032a5a395a5745273a79153413270a19491739753945343717031)) = box27919_7_gram75_run0 := by decide +kernel

private theorem box27919_7_gram75_run : box27919_7_gram73_right.bind (run row27919Orientation.signs 14 0x732032a5a395a5745273a79153413270a19491739753945343717031) = box27919_7_gram75_run0 :=
  box27919_7_gram75_run0_eq

def box27919_7_gram75 : Tree 12 := .close 14 0x732032a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_7_gram75_checked : box27919_7_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram75_run (by decide +kernel)

def box27919_7_gram73 : Tree 12 := .split 4 0x5341547143717031 3 7 (61745894674291) box27919_7_gram74 box27919_7_gram75
private theorem box27919_7_gram73_checked : box27919_7_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram73_run box27919_7_gram73_left_eq box27919_7_gram73_right_eq box27919_7_gram74_checked box27919_7_gram75_checked

def box27919_7_gram71 : Tree 12 := .split 0 0x0 1 7 (-73345692731867) box27919_7_gram72 box27919_7_gram73
private theorem box27919_7_gram71_checked : box27919_7_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram71_run box27919_7_gram71_left_eq box27919_7_gram71_right_eq box27919_7_gram72_checked box27919_7_gram73_checked

def box27919_7_gram67 : Tree 12 := .split 0 0x0 3 7 (55945995645504) box27919_7_gram68 box27919_7_gram71
private theorem box27919_7_gram67_checked : box27919_7_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram67_run box27919_7_gram67_left_eq box27919_7_gram67_right_eq box27919_7_gram68_checked box27919_7_gram71_checked

def box27919_7_gram59 : Tree 12 := .split 0 0x0 1 7 (-79145591760654) box27919_7_gram60 box27919_7_gram67
private theorem box27919_7_gram59_checked : box27919_7_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram59_run box27919_7_gram59_left_eq box27919_7_gram59_right_eq box27919_7_gram60_checked box27919_7_gram67_checked

def box27919_7_gram45 : Tree 12 := .split 2 0x43755471 3 7 (44346197587929) box27919_7_gram46 box27919_7_gram59
private theorem box27919_7_gram45_checked : box27919_7_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram45_run box27919_7_gram45_left_eq box27919_7_gram45_right_eq box27919_7_gram46_checked box27919_7_gram59_checked

def box27919_7_gram27 : Tree 12 := .split 1 0x9783 1 7 (-90745389818229) box27919_7_gram28 box27919_7_gram45
theorem box27919_7_gram27_checked : box27919_7_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram27_run box27919_7_gram27_left_eq box27919_7_gram27_right_eq box27919_7_gram28_checked box27919_7_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
