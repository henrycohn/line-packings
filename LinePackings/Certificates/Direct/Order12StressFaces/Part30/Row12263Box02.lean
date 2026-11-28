module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12263_2_start : Option (Grid 12) := box12263_2_startRows.map Grid.ofRows
private theorem box12263_2_start_eq : (some (angleStart row12263Pattern row12263Cuts (204526754952379, 204896190859312))) = box12263_2_start := by decide +kernel

private def box12263_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_start.bind (run row12263Orientation.signs 16 0x9271403121303210213032102130321043912130321072b6b976a97491742130))).map Grid.toRows)
private def box12263_2_gram0_run0 : Option (Grid 12) := box12263_2_gram0_run0Rows.map Grid.ofRows
private theorem box12263_2_gram0_run0_eq : (box12263_2_start.bind (run row12263Orientation.signs 16 0x9271403121303210213032102130321043912130321072b6b976a97491742130)) = box12263_2_gram0_run0 := by decide +kernel

private theorem box12263_2_gram0_run : box12263_2_start.bind (run row12263Orientation.signs 16 0x9271403121303210213032102130321043912130321072b6b976a97491742130) = box12263_2_gram0_run0 :=
  box12263_2_gram0_run0_eq

private def box12263_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram0_run0 0 0 6 8 (-110324860391599) false).map Grid.toRows)
private def box12263_2_gram0_left : Option (Grid 12) := box12263_2_gram0_leftRows.map Grid.ofRows
private theorem box12263_2_gram0_left_eq : splitChild? row12263Orientation.signs box12263_2_gram0_run0 0 0 6 8 (-110324860391599) false = box12263_2_gram0_left := by decide +kernel

private def box12263_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram0_run0 0 0 6 8 (-110324860391599) true).map Grid.toRows)
private def box12263_2_gram0_right : Option (Grid 12) := box12263_2_gram0_rightRows.map Grid.ofRows
private theorem box12263_2_gram0_right_eq : splitChild? row12263Orientation.signs box12263_2_gram0_run0 0 0 6 8 (-110324860391599) true = box12263_2_gram0_right := by decide +kernel

private def box12263_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram0_left.bind (run row12263Orientation.signs 23 0x81208296869292808296927172912130328082969271904140312130431032808296927140312130431032808296))).map Grid.toRows)
private def box12263_2_gram1_run0 : Option (Grid 12) := box12263_2_gram1_run0Rows.map Grid.ofRows
private theorem box12263_2_gram1_run0_eq : (box12263_2_gram0_left.bind (run row12263Orientation.signs 23 0x81208296869292808296927172912130328082969271904140312130431032808296927140312130431032808296)) = box12263_2_gram1_run0 := by decide +kernel

private theorem box12263_2_gram1_run : box12263_2_gram0_left.bind (run row12263Orientation.signs 23 0x81208296869292808296927172912130328082969271904140312130431032808296927140312130431032808296) = box12263_2_gram1_run0 :=
  box12263_2_gram1_run0_eq

def box12263_2_gram1 : Tree 12 := .close 23 0x81208296869292808296927172912130328082969271904140312130431032808296927140312130431032808296
private theorem box12263_2_gram1_checked : box12263_2_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12263_2_gram1_run (by decide +kernel)

private def box12263_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram0_right.bind (run row12263Orientation.signs 12 0x958081939341904140314310403143104031431040314310))).map Grid.toRows)
private def box12263_2_gram2_run0 : Option (Grid 12) := box12263_2_gram2_run0Rows.map Grid.ofRows
private theorem box12263_2_gram2_run0_eq : (box12263_2_gram0_right.bind (run row12263Orientation.signs 12 0x958081939341904140314310403143104031431040314310)) = box12263_2_gram2_run0 := by decide +kernel

private theorem box12263_2_gram2_run : box12263_2_gram0_right.bind (run row12263Orientation.signs 12 0x958081939341904140314310403143104031431040314310) = box12263_2_gram2_run0 :=
  box12263_2_gram2_run0_eq

private def box12263_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_run0 0 0 8 11 (-110324860391599) false).map Grid.toRows)
private def box12263_2_gram2_left : Option (Grid 12) := box12263_2_gram2_leftRows.map Grid.ofRows
private theorem box12263_2_gram2_left_eq : splitChild? row12263Orientation.signs box12263_2_gram2_run0 0 0 8 11 (-110324860391599) false = box12263_2_gram2_left := by decide +kernel

private def box12263_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_run0 0 0 8 11 (-110324860391599) true).map Grid.toRows)
private def box12263_2_gram2_right : Option (Grid 12) := box12263_2_gram2_rightRows.map Grid.ofRows
private theorem box12263_2_gram2_right_eq : splitChild? row12263Orientation.signs box12263_2_gram2_run0 0 0 8 11 (-110324860391599) true = box12263_2_gram2_right := by decide +kernel

private theorem box12263_2_gram3_run : box12263_2_gram2_left.bind (run row12263Orientation.signs 0 0x0) = box12263_2_gram2_left :=
  run_from_zero row12263Orientation.signs 0 box12263_2_gram2_left

private def box12263_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_left 0 0 6 8 (-63039195157743) false).map Grid.toRows)
private def box12263_2_gram3_left : Option (Grid 12) := box12263_2_gram3_leftRows.map Grid.ofRows
private theorem box12263_2_gram3_left_eq : splitChild? row12263Orientation.signs box12263_2_gram2_left 0 0 6 8 (-63039195157743) false = box12263_2_gram3_left := by decide +kernel

private def box12263_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_left 0 0 6 8 (-63039195157743) true).map Grid.toRows)
private def box12263_2_gram3_right : Option (Grid 12) := box12263_2_gram3_rightRows.map Grid.ofRows
private theorem box12263_2_gram3_right_eq : splitChild? row12263Orientation.signs box12263_2_gram2_left 0 0 6 8 (-63039195157743) true = box12263_2_gram3_right := by decide +kernel

private def box12263_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram3_left.bind (run row12263Orientation.signs 17 0x312032762176613063b772b6b285607263ba72b68296b3a2927172bab28561988296))).map Grid.toRows)
private def box12263_2_gram4_run0 : Option (Grid 12) := box12263_2_gram4_run0Rows.map Grid.ofRows
private theorem box12263_2_gram4_run0_eq : (box12263_2_gram3_left.bind (run row12263Orientation.signs 17 0x312032762176613063b772b6b285607263ba72b68296b3a2927172bab28561988296)) = box12263_2_gram4_run0 := by decide +kernel

private theorem box12263_2_gram4_run : box12263_2_gram3_left.bind (run row12263Orientation.signs 17 0x312032762176613063b772b6b285607263ba72b68296b3a2927172bab28561988296) = box12263_2_gram4_run0 :=
  box12263_2_gram4_run0_eq

def box12263_2_gram4 : Tree 12 := .close 17 0x312032762176613063b772b6b285607263ba72b68296b3a2927172bab28561988296
private theorem box12263_2_gram4_checked : box12263_2_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12263_2_gram4_run (by decide +kernel)

private theorem box12263_2_gram5_run : box12263_2_gram3_right.bind (run row12263Orientation.signs 0 0x0) = box12263_2_gram3_right :=
  run_from_zero row12263Orientation.signs 0 box12263_2_gram3_right

private def box12263_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram3_right 0 0 8 11 (-157610525625456) false).map Grid.toRows)
private def box12263_2_gram5_left : Option (Grid 12) := box12263_2_gram5_leftRows.map Grid.ofRows
private theorem box12263_2_gram5_left_eq : splitChild? row12263Orientation.signs box12263_2_gram3_right 0 0 8 11 (-157610525625456) false = box12263_2_gram5_left := by decide +kernel

private def box12263_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram3_right 0 0 8 11 (-157610525625456) true).map Grid.toRows)
private def box12263_2_gram5_right : Option (Grid 12) := box12263_2_gram5_rightRows.map Grid.ofRows
private theorem box12263_2_gram5_right_eq : splitChild? row12263Orientation.signs box12263_2_gram3_right 0 0 8 11 (-157610525625456) true = box12263_2_gram5_right := by decide +kernel

private def box12263_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_2_gram6_run0 : Option (Grid 12) := box12263_2_gram6_run0Rows.map Grid.ofRows
private theorem box12263_2_gram6_run0_eq : (box12263_2_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_2_gram6_run0 := by decide +kernel

private theorem box12263_2_gram6_run : box12263_2_gram5_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_2_gram6_run0 :=
  box12263_2_gram6_run0_eq

private def box12263_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram6_run0 0 0 6 8 (-39396362540815) false).map Grid.toRows)
private def box12263_2_gram6_left : Option (Grid 12) := box12263_2_gram6_leftRows.map Grid.ofRows
private theorem box12263_2_gram6_left_eq : splitChild? row12263Orientation.signs box12263_2_gram6_run0 0 0 6 8 (-39396362540815) false = box12263_2_gram6_left := by decide +kernel

private def box12263_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram6_run0 0 0 6 8 (-39396362540815) true).map Grid.toRows)
private def box12263_2_gram6_right : Option (Grid 12) := box12263_2_gram6_rightRows.map Grid.ofRows
private theorem box12263_2_gram6_right_eq : splitChild? row12263Orientation.signs box12263_2_gram6_run0 0 0 6 8 (-39396362540815) true = box12263_2_gram6_right := by decide +kernel

private def box12263_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram6_left.bind (run row12263Orientation.signs 18 0x932121303210219792b672b6b296b985b2859562729192712130321065b8219782969286))).map Grid.toRows)
private def box12263_2_gram7_run0 : Option (Grid 12) := box12263_2_gram7_run0Rows.map Grid.ofRows
private theorem box12263_2_gram7_run0_eq : (box12263_2_gram6_left.bind (run row12263Orientation.signs 18 0x932121303210219792b672b6b296b985b2859562729192712130321065b8219782969286)) = box12263_2_gram7_run0 := by decide +kernel

private theorem box12263_2_gram7_run : box12263_2_gram6_left.bind (run row12263Orientation.signs 18 0x932121303210219792b672b6b296b985b2859562729192712130321065b8219782969286) = box12263_2_gram7_run0 :=
  box12263_2_gram7_run0_eq

def box12263_2_gram7 : Tree 12 := .close 18 0x932121303210219792b672b6b296b985b2859562729192712130321065b8219782969286
private theorem box12263_2_gram7_checked : box12263_2_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_2_gram7_run (by decide +kernel)

private def box12263_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram6_right.bind (run row12263Orientation.signs 21 0x312032a8a8b7219772b6b2869286a27682b587627291927121303210219772b6b28682b5a8b687b6b286))).map Grid.toRows)
private def box12263_2_gram8_run0 : Option (Grid 12) := box12263_2_gram8_run0Rows.map Grid.ofRows
private theorem box12263_2_gram8_run0_eq : (box12263_2_gram6_right.bind (run row12263Orientation.signs 21 0x312032a8a8b7219772b6b2869286a27682b587627291927121303210219772b6b28682b5a8b687b6b286)) = box12263_2_gram8_run0 := by decide +kernel

private theorem box12263_2_gram8_run : box12263_2_gram6_right.bind (run row12263Orientation.signs 21 0x312032a8a8b7219772b6b2869286a27682b587627291927121303210219772b6b28682b5a8b687b6b286) = box12263_2_gram8_run0 :=
  box12263_2_gram8_run0_eq

def box12263_2_gram8 : Tree 12 := .close 21 0x312032a8a8b7219772b6b2869286a27682b587627291927121303210219772b6b28682b5a8b687b6b286
private theorem box12263_2_gram8_checked : box12263_2_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12263_2_gram8_run (by decide +kernel)

def box12263_2_gram6 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-39396362540815) box12263_2_gram7 box12263_2_gram8
private theorem box12263_2_gram6_checked : box12263_2_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_2_gram6_run box12263_2_gram6_left_eq box12263_2_gram6_right_eq box12263_2_gram7_checked box12263_2_gram8_checked

private def box12263_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram5_right.bind (run row12263Orientation.signs 19 0x82b682b5b28582a33210219772b6b296b9859271a8b672b6b2969586b985956265b8a8b787b6))).map Grid.toRows)
private def box12263_2_gram9_run0 : Option (Grid 12) := box12263_2_gram9_run0Rows.map Grid.ofRows
private theorem box12263_2_gram9_run0_eq : (box12263_2_gram5_right.bind (run row12263Orientation.signs 19 0x82b682b5b28582a33210219772b6b296b9859271a8b672b6b2969586b985956265b8a8b787b6)) = box12263_2_gram9_run0 := by decide +kernel

private theorem box12263_2_gram9_run : box12263_2_gram5_right.bind (run row12263Orientation.signs 19 0x82b682b5b28582a33210219772b6b296b9859271a8b672b6b2969586b985956265b8a8b787b6) = box12263_2_gram9_run0 :=
  box12263_2_gram9_run0_eq

def box12263_2_gram9 : Tree 12 := .close 19 0x82b682b5b28582a33210219772b6b296b9859271a8b672b6b2969586b985956265b8a8b787b6
private theorem box12263_2_gram9_checked : box12263_2_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12263_2_gram9_run (by decide +kernel)

def box12263_2_gram5 : Tree 12 := .split 0 0x0 8 11 (-157610525625456) box12263_2_gram6 box12263_2_gram9
private theorem box12263_2_gram5_checked : box12263_2_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12263_2_gram5_run box12263_2_gram5_left_eq box12263_2_gram5_right_eq box12263_2_gram6_checked box12263_2_gram9_checked

def box12263_2_gram3 : Tree 12 := .split 0 0x0 6 8 (-63039195157743) box12263_2_gram4 box12263_2_gram5
private theorem box12263_2_gram3_checked : box12263_2_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12263_2_gram3_run box12263_2_gram3_left_eq box12263_2_gram3_right_eq box12263_2_gram4_checked box12263_2_gram5_checked

private theorem box12263_2_gram10_run : box12263_2_gram2_right.bind (run row12263Orientation.signs 0 0x0) = box12263_2_gram2_right :=
  run_from_zero row12263Orientation.signs 0 box12263_2_gram2_right

private def box12263_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_right 0 0 6 8 (-63039195157743) false).map Grid.toRows)
private def box12263_2_gram10_left : Option (Grid 12) := box12263_2_gram10_leftRows.map Grid.ofRows
private theorem box12263_2_gram10_left_eq : splitChild? row12263Orientation.signs box12263_2_gram2_right 0 0 6 8 (-63039195157743) false = box12263_2_gram10_left := by decide +kernel

private def box12263_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram2_right 0 0 6 8 (-63039195157743) true).map Grid.toRows)
private def box12263_2_gram10_right : Option (Grid 12) := box12263_2_gram10_rightRows.map Grid.ofRows
private theorem box12263_2_gram10_right_eq : splitChild? row12263Orientation.signs box12263_2_gram2_right 0 0 6 8 (-63039195157743) true = box12263_2_gram10_right := by decide +kernel

private def box12263_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986))).map Grid.toRows)
private def box12263_2_gram11_run0 : Option (Grid 12) := box12263_2_gram11_run0Rows.map Grid.ofRows
private theorem box12263_2_gram11_run0_eq : (box12263_2_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986)) = box12263_2_gram11_run0 := by decide +kernel

private theorem box12263_2_gram11_run : box12263_2_gram10_left.bind (run row12263Orientation.signs 6 0xa8b6a896a8b7a9b687b6b986) = box12263_2_gram11_run0 :=
  box12263_2_gram11_run0_eq

def box12263_2_gram11 : Tree 12 := .close 6 0xa8b6a896a8b7a9b687b6b986
private theorem box12263_2_gram11_checked : box12263_2_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_2_gram11_run (by decide +kernel)

private def box12263_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896))).map Grid.toRows)
private def box12263_2_gram12_run0 : Option (Grid 12) := box12263_2_gram12_run0Rows.map Grid.ofRows
private theorem box12263_2_gram12_run0_eq : (box12263_2_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896)) = box12263_2_gram12_run0 := by decide +kernel

private theorem box12263_2_gram12_run : box12263_2_gram10_right.bind (run row12263Orientation.signs 4 0xb2a5a8b787b6a896) = box12263_2_gram12_run0 :=
  box12263_2_gram12_run0_eq

private def box12263_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram12_run0 0 0 8 11 (-63039195157743) false).map Grid.toRows)
private def box12263_2_gram12_left : Option (Grid 12) := box12263_2_gram12_leftRows.map Grid.ofRows
private theorem box12263_2_gram12_left_eq : splitChild? row12263Orientation.signs box12263_2_gram12_run0 0 0 8 11 (-63039195157743) false = box12263_2_gram12_left := by decide +kernel

private def box12263_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_2_gram12_run0 0 0 8 11 (-63039195157743) true).map Grid.toRows)
private def box12263_2_gram12_right : Option (Grid 12) := box12263_2_gram12_rightRows.map Grid.ofRows
private theorem box12263_2_gram12_right_eq : splitChild? row12263Orientation.signs box12263_2_gram12_run0 0 0 8 11 (-63039195157743) true = box12263_2_gram12_right := by decide +kernel

private def box12263_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296b9859271958072b6b2969271903193b863b8b38787b672b6b296b985))).map Grid.toRows)
private def box12263_2_gram13_run0 : Option (Grid 12) := box12263_2_gram13_run0Rows.map Grid.ofRows
private theorem box12263_2_gram13_run0_eq : (box12263_2_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296b9859271958072b6b2969271903193b863b8b38787b672b6b296b985)) = box12263_2_gram13_run0 := by decide +kernel

private theorem box12263_2_gram13_run : box12263_2_gram12_left.bind (run row12263Orientation.signs 26 0x3210219772b6b29632767291923121303210219772b6b296b9859271958072b6b2969271903193b863b8b38787b672b6b296b985) = box12263_2_gram13_run0 :=
  box12263_2_gram13_run0_eq

def box12263_2_gram13 : Tree 12 := .close 26 0x3210219772b6b29632767291923121303210219772b6b296b9859271958072b6b2969271903193b863b8b38787b672b6b296b985
private theorem box12263_2_gram13_checked : box12263_2_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12263_2_gram13_run (by decide +kernel)

private def box12263_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_2_gram12_right.bind (run row12263Orientation.signs 12 0xa08484a08490a086a083a0b2906260b8a8b6b086b085b083))).map Grid.toRows)
private def box12263_2_gram14_run0 : Option (Grid 12) := box12263_2_gram14_run0Rows.map Grid.ofRows
private theorem box12263_2_gram14_run0_eq : (box12263_2_gram12_right.bind (run row12263Orientation.signs 12 0xa08484a08490a086a083a0b2906260b8a8b6b086b085b083)) = box12263_2_gram14_run0 := by decide +kernel

private theorem box12263_2_gram14_run : box12263_2_gram12_right.bind (run row12263Orientation.signs 12 0xa08484a08490a086a083a0b2906260b8a8b6b086b085b083) = box12263_2_gram14_run0 :=
  box12263_2_gram14_run0_eq

def box12263_2_gram14 : Tree 12 := .close 12 0xa08484a08490a086a083a0b2906260b8a8b6b086b085b083
private theorem box12263_2_gram14_checked : box12263_2_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_2_gram14_run (by decide +kernel)

def box12263_2_gram12 : Tree 12 := .split 4 0xb2a5a8b787b6a896 8 11 (-63039195157743) box12263_2_gram13 box12263_2_gram14
private theorem box12263_2_gram12_checked : box12263_2_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_2_gram12_run box12263_2_gram12_left_eq box12263_2_gram12_right_eq box12263_2_gram13_checked box12263_2_gram14_checked

def box12263_2_gram10 : Tree 12 := .split 0 0x0 6 8 (-63039195157743) box12263_2_gram11 box12263_2_gram12
private theorem box12263_2_gram10_checked : box12263_2_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12263_2_gram10_run box12263_2_gram10_left_eq box12263_2_gram10_right_eq box12263_2_gram11_checked box12263_2_gram12_checked

def box12263_2_gram2 : Tree 12 := .split 12 0x958081939341904140314310403143104031431040314310 8 11 (-110324860391599) box12263_2_gram3 box12263_2_gram10
private theorem box12263_2_gram2_checked : box12263_2_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_2_gram2_run box12263_2_gram2_left_eq box12263_2_gram2_right_eq box12263_2_gram3_checked box12263_2_gram10_checked

def box12263_2_gram0 : Tree 12 := .split 16 0x9271403121303210213032102130321043912130321072b6b976a97491742130 6 8 (-110324860391599) box12263_2_gram1 box12263_2_gram2
private theorem box12263_2_gram0_checked : box12263_2_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_2_start = true :=
  Tree.checkToFrom_split_eq box12263_2_gram0_run box12263_2_gram0_left_eq box12263_2_gram0_right_eq box12263_2_gram1_checked box12263_2_gram2_checked

def box12263_2 : CoherenceTree 12 := .box box12263_2_gram0

theorem box12263_2_checked : box12263_2.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12263_2_gram0)
    box12263_2_start_eq box12263_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
