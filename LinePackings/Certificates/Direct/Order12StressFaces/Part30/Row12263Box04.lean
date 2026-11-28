module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12263_4_start : Option (Grid 12) := box12263_4_startRows.map Grid.ofRows
private theorem box12263_4_start_eq : (some (angleStart row12263Pattern row12263Cuts (205265626766245, 205635062673177))) = box12263_4_start := by decide +kernel

private def box12263_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_start.bind (run row12263Orientation.signs 16 0x927121303210213032102130321043912130321072b6b976a974917421303210))).map Grid.toRows)
private def box12263_4_gram0_run0 : Option (Grid 12) := box12263_4_gram0_run0Rows.map Grid.ofRows
private theorem box12263_4_gram0_run0_eq : (box12263_4_start.bind (run row12263Orientation.signs 16 0x927121303210213032102130321043912130321072b6b976a974917421303210)) = box12263_4_gram0_run0 := by decide +kernel

private theorem box12263_4_gram0_run : box12263_4_start.bind (run row12263Orientation.signs 16 0x927121303210213032102130321043912130321072b6b976a974917421303210) = box12263_4_gram0_run0 :=
  box12263_4_gram0_run0_eq

private def box12263_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram0_run0 0 0 6 8 (-111770001300544) false).map Grid.toRows)
private def box12263_4_gram0_left : Option (Grid 12) := box12263_4_gram0_leftRows.map Grid.ofRows
private theorem box12263_4_gram0_left_eq : splitChild? row12263Orientation.signs box12263_4_gram0_run0 0 0 6 8 (-111770001300544) false = box12263_4_gram0_left := by decide +kernel

private def box12263_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram0_run0 0 0 6 8 (-111770001300544) true).map Grid.toRows)
private def box12263_4_gram0_right : Option (Grid 12) := box12263_4_gram0_rightRows.map Grid.ofRows
private theorem box12263_4_gram0_right_eq : splitChild? row12263Orientation.signs box12263_4_gram0_run0 0 0 6 8 (-111770001300544) true = box12263_4_gram0_right := by decide +kernel

private def box12263_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram0_left.bind (run row12263Orientation.signs 10 0x3280829692712130328082969271213032808296))).map Grid.toRows)
private def box12263_4_gram1_run0 : Option (Grid 12) := box12263_4_gram1_run0Rows.map Grid.ofRows
private theorem box12263_4_gram1_run0_eq : (box12263_4_gram0_left.bind (run row12263Orientation.signs 10 0x3280829692712130328082969271213032808296)) = box12263_4_gram1_run0 := by decide +kernel

private theorem box12263_4_gram1_run : box12263_4_gram0_left.bind (run row12263Orientation.signs 10 0x3280829692712130328082969271213032808296) = box12263_4_gram1_run0 :=
  box12263_4_gram1_run0_eq

private def box12263_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram1_run0 0 0 8 11 (-111770001300544) false).map Grid.toRows)
private def box12263_4_gram1_left : Option (Grid 12) := box12263_4_gram1_leftRows.map Grid.ofRows
private theorem box12263_4_gram1_left_eq : splitChild? row12263Orientation.signs box12263_4_gram1_run0 0 0 8 11 (-111770001300544) false = box12263_4_gram1_left := by decide +kernel

private def box12263_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram1_run0 0 0 8 11 (-111770001300544) true).map Grid.toRows)
private def box12263_4_gram1_right : Option (Grid 12) := box12263_4_gram1_rightRows.map Grid.ofRows
private theorem box12263_4_gram1_right_eq : splitChild? row12263Orientation.signs box12263_4_gram1_run0 0 0 8 11 (-111770001300544) true = box12263_4_gram1_right := by decide +kernel

private def box12263_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130))).map Grid.toRows)
private def box12263_4_gram2_run0 : Option (Grid 12) := box12263_4_gram2_run0Rows.map Grid.ofRows
private theorem box12263_4_gram2_run0_eq : (box12263_4_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130)) = box12263_4_gram2_run0 := by decide +kernel

private theorem box12263_4_gram2_run : box12263_4_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130) = box12263_4_gram2_run0 :=
  box12263_4_gram2_run0_eq

def box12263_4_gram2 : Tree 12 := .close 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130
private theorem box12263_4_gram2_checked : box12263_4_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram2_run (by decide +kernel)

private def box12263_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram1_right.bind (run row12263Orientation.signs 8 0xb285b298b896b296b985958292712130))).map Grid.toRows)
private def box12263_4_gram3_run0 : Option (Grid 12) := box12263_4_gram3_run0Rows.map Grid.ofRows
private theorem box12263_4_gram3_run0_eq : (box12263_4_gram1_right.bind (run row12263Orientation.signs 8 0xb285b298b896b296b985958292712130)) = box12263_4_gram3_run0 := by decide +kernel

private theorem box12263_4_gram3_run : box12263_4_gram1_right.bind (run row12263Orientation.signs 8 0xb285b298b896b296b985958292712130) = box12263_4_gram3_run0 :=
  box12263_4_gram3_run0_eq

def box12263_4_gram3 : Tree 12 := .close 8 0xb285b298b896b296b985958292712130
private theorem box12263_4_gram3_checked : box12263_4_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_4_gram3_run (by decide +kernel)

def box12263_4_gram1 : Tree 12 := .split 10 0x3280829692712130328082969271213032808296 8 11 (-111770001300544) box12263_4_gram2 box12263_4_gram3
private theorem box12263_4_gram1_checked : box12263_4_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_4_gram1_run box12263_4_gram1_left_eq box12263_4_gram1_right_eq box12263_4_gram2_checked box12263_4_gram3_checked

private def box12263_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram0_right.bind (run row12263Orientation.signs 11 0x84908193934195804310904140314310403143104031))).map Grid.toRows)
private def box12263_4_gram4_run0 : Option (Grid 12) := box12263_4_gram4_run0Rows.map Grid.ofRows
private theorem box12263_4_gram4_run0_eq : (box12263_4_gram0_right.bind (run row12263Orientation.signs 11 0x84908193934195804310904140314310403143104031)) = box12263_4_gram4_run0 := by decide +kernel

private theorem box12263_4_gram4_run : box12263_4_gram0_right.bind (run row12263Orientation.signs 11 0x84908193934195804310904140314310403143104031) = box12263_4_gram4_run0 :=
  box12263_4_gram4_run0_eq

private def box12263_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram4_run0 0 0 8 11 (-111770001300544) false).map Grid.toRows)
private def box12263_4_gram4_left : Option (Grid 12) := box12263_4_gram4_leftRows.map Grid.ofRows
private theorem box12263_4_gram4_left_eq : splitChild? row12263Orientation.signs box12263_4_gram4_run0 0 0 8 11 (-111770001300544) false = box12263_4_gram4_left := by decide +kernel

private def box12263_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram4_run0 0 0 8 11 (-111770001300544) true).map Grid.toRows)
private def box12263_4_gram4_right : Option (Grid 12) := box12263_4_gram4_rightRows.map Grid.ofRows
private theorem box12263_4_gram4_right_eq : splitChild? row12263Orientation.signs box12263_4_gram4_run0 0 0 8 11 (-111770001300544) true = box12263_4_gram4_right := by decide +kernel

private def box12263_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_4_gram5_run0 : Option (Grid 12) := box12263_4_gram5_run0Rows.map Grid.ofRows
private theorem box12263_4_gram5_run0_eq : (box12263_4_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_4_gram5_run0 := by decide +kernel

private theorem box12263_4_gram5_run : box12263_4_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_4_gram5_run0 :=
  box12263_4_gram5_run0_eq

private def box12263_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram5_run0 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box12263_4_gram5_left : Option (Grid 12) := box12263_4_gram5_leftRows.map Grid.ofRows
private theorem box12263_4_gram5_left_eq : splitChild? row12263Orientation.signs box12263_4_gram5_run0 0 0 6 8 (-64837470614227) false = box12263_4_gram5_left := by decide +kernel

private def box12263_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram5_run0 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box12263_4_gram5_right : Option (Grid 12) := box12263_4_gram5_rightRows.map Grid.ofRows
private theorem box12263_4_gram5_right_eq : splitChild? row12263Orientation.signs box12263_4_gram5_run0 0 0 6 8 (-64837470614227) true = box12263_4_gram5_right := by decide +kernel

private def box12263_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram5_left.bind (run row12263Orientation.signs 32 0x9431932143212130321042b621963276b4a2617242919271648061302130321042ba63b7219772b6a2763276b285b3a26372607272b68296b285927172b68296927172baa2b6b28561988296))).map Grid.toRows)
private def box12263_4_gram6_run0 : Option (Grid 12) := box12263_4_gram6_run0Rows.map Grid.ofRows
private theorem box12263_4_gram6_run0_eq : (box12263_4_gram5_left.bind (run row12263Orientation.signs 32 0x9431932143212130321042b621963276b4a2617242919271648061302130321042ba63b7219772b6a2763276b285b3a26372607272b68296b285927172b68296927172baa2b6b28561988296)) = box12263_4_gram6_run0 := by decide +kernel

private def box12263_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram6_run0.bind (run row12263Orientation.signs 6 0x9431932143212130321042b6))).map Grid.toRows)
private def box12263_4_gram6_run32 : Option (Grid 12) := box12263_4_gram6_run32Rows.map Grid.ofRows
private theorem box12263_4_gram6_run32_eq : (box12263_4_gram6_run0.bind (run row12263Orientation.signs 6 0x9431932143212130321042b6)) = box12263_4_gram6_run32 := by decide +kernel

private theorem box12263_4_gram6_run : box12263_4_gram5_left.bind (run row12263Orientation.signs 38 0x9431932143212130321042b621963276b4a2617242919271648061302130321042ba63b7219772b6a2763276b285b3a26372607272b68296b285927172b68296927172baa2b6b28561988296) = box12263_4_gram6_run32 :=
  run_from_eq row12263Orientation.signs 32 6 0x9431932143212130321042b621963276b4a2617242919271648061302130321042ba63b7219772b6a2763276b285b3a26372607272b68296b285927172b68296927172baa2b6b28561988296 box12263_4_gram6_run0_eq (box12263_4_gram6_run32_eq)

def box12263_4_gram6 : Tree 12 := .close 38 0x9431932143212130321042b621963276b4a2617242919271648061302130321042ba63b7219772b6a2763276b285b3a26372607272b68296b285927172b68296927172baa2b6b28561988296
private theorem box12263_4_gram6_checked : box12263_4_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram6_run (by decide +kernel)

private theorem box12263_4_gram7_run : box12263_4_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_4_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_4_gram5_right

private def box12263_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram5_right 0 0 8 11 (-158702531986861) false).map Grid.toRows)
private def box12263_4_gram7_left : Option (Grid 12) := box12263_4_gram7_leftRows.map Grid.ofRows
private theorem box12263_4_gram7_left_eq : splitChild? row12263Orientation.signs box12263_4_gram5_right 0 0 8 11 (-158702531986861) false = box12263_4_gram7_left := by decide +kernel

private def box12263_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram5_right 0 0 8 11 (-158702531986861) true).map Grid.toRows)
private def box12263_4_gram7_right : Option (Grid 12) := box12263_4_gram7_rightRows.map Grid.ofRows
private theorem box12263_4_gram7_right_eq : splitChild? row12263Orientation.signs box12263_4_gram5_right 0 0 8 11 (-158702531986861) true = box12263_4_gram7_right := by decide +kernel

private def box12263_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_4_gram8_run0 : Option (Grid 12) := box12263_4_gram8_run0Rows.map Grid.ofRows
private theorem box12263_4_gram8_run0_eq : (box12263_4_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_4_gram8_run0 := by decide +kernel

private theorem box12263_4_gram8_run : box12263_4_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_4_gram8_run0 :=
  box12263_4_gram8_run0_eq

private def box12263_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram8_run0 0 0 6 8 (-41371205271069) false).map Grid.toRows)
private def box12263_4_gram8_left : Option (Grid 12) := box12263_4_gram8_leftRows.map Grid.ofRows
private theorem box12263_4_gram8_left_eq : splitChild? row12263Orientation.signs box12263_4_gram8_run0 0 0 6 8 (-41371205271069) false = box12263_4_gram8_left := by decide +kernel

private def box12263_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram8_run0 0 0 6 8 (-41371205271069) true).map Grid.toRows)
private def box12263_4_gram8_right : Option (Grid 12) := box12263_4_gram8_rightRows.map Grid.ofRows
private theorem box12263_4_gram8_right_eq : splitChild? row12263Orientation.signs box12263_4_gram8_run0 0 0 6 8 (-41371205271069) true = box12263_4_gram8_right := by decide +kernel

private def box12263_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram8_left.bind (run row12263Orientation.signs 13 0x82b68296b2859271213032102197829692712130321021979286))).map Grid.toRows)
private def box12263_4_gram9_run0 : Option (Grid 12) := box12263_4_gram9_run0Rows.map Grid.ofRows
private theorem box12263_4_gram9_run0_eq : (box12263_4_gram8_left.bind (run row12263Orientation.signs 13 0x82b68296b2859271213032102197829692712130321021979286)) = box12263_4_gram9_run0 := by decide +kernel

private theorem box12263_4_gram9_run : box12263_4_gram8_left.bind (run row12263Orientation.signs 13 0x82b68296b2859271213032102197829692712130321021979286) = box12263_4_gram9_run0 :=
  box12263_4_gram9_run0_eq

def box12263_4_gram9 : Tree 12 := .close 13 0x82b68296b2859271213032102197829692712130321021979286
private theorem box12263_4_gram9_checked : box12263_4_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram9_run (by decide +kernel)

private def box12263_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram8_right.bind (run row12263Orientation.signs 20 0x327663827291927121303210219772b6b286928682b521303210219772b6b28682b5b28682b5b286))).map Grid.toRows)
private def box12263_4_gram10_run0 : Option (Grid 12) := box12263_4_gram10_run0Rows.map Grid.ofRows
private theorem box12263_4_gram10_run0_eq : (box12263_4_gram8_right.bind (run row12263Orientation.signs 20 0x327663827291927121303210219772b6b286928682b521303210219772b6b28682b5b28682b5b286)) = box12263_4_gram10_run0 := by decide +kernel

private theorem box12263_4_gram10_run : box12263_4_gram8_right.bind (run row12263Orientation.signs 20 0x327663827291927121303210219772b6b286928682b521303210219772b6b28682b5b28682b5b286) = box12263_4_gram10_run0 :=
  box12263_4_gram10_run0_eq

def box12263_4_gram10 : Tree 12 := .close 20 0x327663827291927121303210219772b6b286928682b521303210219772b6b28682b5b28682b5b286
private theorem box12263_4_gram10_checked : box12263_4_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box12263_4_gram10_run (by decide +kernel)

def box12263_4_gram8 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-41371205271069) box12263_4_gram9 box12263_4_gram10
private theorem box12263_4_gram8_checked : box12263_4_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box12263_4_gram8_run box12263_4_gram8_left_eq box12263_4_gram8_right_eq box12263_4_gram9_checked box12263_4_gram10_checked

private def box12263_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram7_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6))).map Grid.toRows)
private def box12263_4_gram11_run0 : Option (Grid 12) := box12263_4_gram11_run0Rows.map Grid.ofRows
private theorem box12263_4_gram11_run0_eq : (box12263_4_gram7_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6)) = box12263_4_gram11_run0 := by decide +kernel

private theorem box12263_4_gram11_run : box12263_4_gram7_right.bind (run row12263Orientation.signs 3 0x65b8a8b787b6) = box12263_4_gram11_run0 :=
  box12263_4_gram11_run0_eq

private def box12263_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram11_run0 0 0 6 8 (-41371205271069) false).map Grid.toRows)
private def box12263_4_gram11_left : Option (Grid 12) := box12263_4_gram11_leftRows.map Grid.ofRows
private theorem box12263_4_gram11_left_eq : splitChild? row12263Orientation.signs box12263_4_gram11_run0 0 0 6 8 (-41371205271069) false = box12263_4_gram11_left := by decide +kernel

private def box12263_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram11_run0 0 0 6 8 (-41371205271069) true).map Grid.toRows)
private def box12263_4_gram11_right : Option (Grid 12) := box12263_4_gram11_rightRows.map Grid.ofRows
private theorem box12263_4_gram11_right_eq : splitChild? row12263Orientation.signs box12263_4_gram11_run0 0 0 6 8 (-41371205271069) true = box12263_4_gram11_right := by decide +kernel

private def box12263_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram11_left.bind (run row12263Orientation.signs 13 0x72919271972121303210219797b672b6b296b986b985956265b8))).map Grid.toRows)
private def box12263_4_gram12_run0 : Option (Grid 12) := box12263_4_gram12_run0Rows.map Grid.ofRows
private theorem box12263_4_gram12_run0_eq : (box12263_4_gram11_left.bind (run row12263Orientation.signs 13 0x72919271972121303210219797b672b6b296b986b985956265b8)) = box12263_4_gram12_run0 := by decide +kernel

private theorem box12263_4_gram12_run : box12263_4_gram11_left.bind (run row12263Orientation.signs 13 0x72919271972121303210219797b672b6b296b986b985956265b8) = box12263_4_gram12_run0 :=
  box12263_4_gram12_run0_eq

def box12263_4_gram12 : Tree 12 := .close 13 0x72919271972121303210219797b672b6b296b986b985956265b8
private theorem box12263_4_gram12_checked : box12263_4_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram12_run (by decide +kernel)

private def box12263_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram11_right.bind (run row12263Orientation.signs 10 0x82b682b5b28582a332102197a8b672b6b2868265))).map Grid.toRows)
private def box12263_4_gram13_run0 : Option (Grid 12) := box12263_4_gram13_run0Rows.map Grid.ofRows
private theorem box12263_4_gram13_run0_eq : (box12263_4_gram11_right.bind (run row12263Orientation.signs 10 0x82b682b5b28582a332102197a8b672b6b2868265)) = box12263_4_gram13_run0 := by decide +kernel

private theorem box12263_4_gram13_run : box12263_4_gram11_right.bind (run row12263Orientation.signs 10 0x82b682b5b28582a332102197a8b672b6b2868265) = box12263_4_gram13_run0 :=
  box12263_4_gram13_run0_eq

def box12263_4_gram13 : Tree 12 := .close 10 0x82b682b5b28582a332102197a8b672b6b2868265
private theorem box12263_4_gram13_checked : box12263_4_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12263_4_gram13_run (by decide +kernel)

def box12263_4_gram11 : Tree 12 := .split 3 0x65b8a8b787b6 6 8 (-41371205271069) box12263_4_gram12 box12263_4_gram13
private theorem box12263_4_gram11_checked : box12263_4_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box12263_4_gram11_run box12263_4_gram11_left_eq box12263_4_gram11_right_eq box12263_4_gram12_checked box12263_4_gram13_checked

def box12263_4_gram7 : Tree 12 := .split 0 0x0 8 11 (-158702531986861) box12263_4_gram8 box12263_4_gram11
private theorem box12263_4_gram7_checked : box12263_4_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_4_gram7_run box12263_4_gram7_left_eq box12263_4_gram7_right_eq box12263_4_gram8_checked box12263_4_gram11_checked

def box12263_4_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-64837470614227) box12263_4_gram6 box12263_4_gram7
private theorem box12263_4_gram5_checked : box12263_4_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_4_gram5_run box12263_4_gram5_left_eq box12263_4_gram5_right_eq box12263_4_gram6_checked box12263_4_gram7_checked

private theorem box12263_4_gram14_run : box12263_4_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_4_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_4_gram4_right

private def box12263_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram4_right 0 0 6 8 (-64837470614227) false).map Grid.toRows)
private def box12263_4_gram14_left : Option (Grid 12) := box12263_4_gram14_leftRows.map Grid.ofRows
private theorem box12263_4_gram14_left_eq : splitChild? row12263Orientation.signs box12263_4_gram4_right 0 0 6 8 (-64837470614227) false = box12263_4_gram14_left := by decide +kernel

private def box12263_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram4_right 0 0 6 8 (-64837470614227) true).map Grid.toRows)
private def box12263_4_gram14_right : Option (Grid 12) := box12263_4_gram14_rightRows.map Grid.ofRows
private theorem box12263_4_gram14_right_eq : splitChild? row12263Orientation.signs box12263_4_gram4_right 0 0 6 8 (-64837470614227) true = box12263_4_gram14_right := by decide +kernel

private def box12263_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram14_left.bind (run row12263Orientation.signs 12 0xb8a6b896a896b98686b9a9b7b985b8a6a8b6a8b787b6a896))).map Grid.toRows)
private def box12263_4_gram15_run0 : Option (Grid 12) := box12263_4_gram15_run0Rows.map Grid.ofRows
private theorem box12263_4_gram15_run0_eq : (box12263_4_gram14_left.bind (run row12263Orientation.signs 12 0xb8a6b896a896b98686b9a9b7b985b8a6a8b6a8b787b6a896)) = box12263_4_gram15_run0 := by decide +kernel

private theorem box12263_4_gram15_run : box12263_4_gram14_left.bind (run row12263Orientation.signs 12 0xb8a6b896a896b98686b9a9b7b985b8a6a8b6a8b787b6a896) = box12263_4_gram15_run0 :=
  box12263_4_gram15_run0_eq

def box12263_4_gram15 : Tree 12 := .close 12 0xb8a6b896a896b98686b9a9b7b985b8a6a8b6a8b787b6a896
private theorem box12263_4_gram15_checked : box12263_4_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram15_run (by decide +kernel)

private theorem box12263_4_gram16_run : box12263_4_gram14_right.bind (run row12263Orientation.signs 0 0x0) = box12263_4_gram14_right :=
  run_from_zero row12263Orientation.signs 0 box12263_4_gram14_right

private def box12263_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram14_right 0 0 8 11 (-64837470614227) false).map Grid.toRows)
private def box12263_4_gram16_left : Option (Grid 12) := box12263_4_gram16_leftRows.map Grid.ofRows
private theorem box12263_4_gram16_left_eq : splitChild? row12263Orientation.signs box12263_4_gram14_right 0 0 8 11 (-64837470614227) false = box12263_4_gram16_left := by decide +kernel

private def box12263_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_4_gram14_right 0 0 8 11 (-64837470614227) true).map Grid.toRows)
private def box12263_4_gram16_right : Option (Grid 12) := box12263_4_gram16_rightRows.map Grid.ofRows
private theorem box12263_4_gram16_right_eq : splitChild? row12263Orientation.signs box12263_4_gram14_right 0 0 8 11 (-64837470614227) true = box12263_4_gram16_right := by decide +kernel

private def box12263_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram16_left.bind (run row12263Orientation.signs 32 0x972121303210219772b6b296b9859562923121303210219772b6b296927121303210219772b6b296927121303210219772b6b296927172b6b296927172b6b296927172b6b296927172b6b296b9859580903165b893b8b38787b6b985))).map Grid.toRows)
private def box12263_4_gram17_run0 : Option (Grid 12) := box12263_4_gram17_run0Rows.map Grid.ofRows
private theorem box12263_4_gram17_run0_eq : (box12263_4_gram16_left.bind (run row12263Orientation.signs 32 0x972121303210219772b6b296b9859562923121303210219772b6b296927121303210219772b6b296927121303210219772b6b296927172b6b296927172b6b296927172b6b296927172b6b296b9859580903165b893b8b38787b6b985)) = box12263_4_gram17_run0 := by decide +kernel

private def box12263_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram17_run0.bind (run row12263Orientation.signs 14 0x972121303210219772b6b296b9859562923121303210219772b6b296))).map Grid.toRows)
private def box12263_4_gram17_run32 : Option (Grid 12) := box12263_4_gram17_run32Rows.map Grid.ofRows
private theorem box12263_4_gram17_run32_eq : (box12263_4_gram17_run0.bind (run row12263Orientation.signs 14 0x972121303210219772b6b296b9859562923121303210219772b6b296)) = box12263_4_gram17_run32 := by decide +kernel

private theorem box12263_4_gram17_run : box12263_4_gram16_left.bind (run row12263Orientation.signs 46 0x972121303210219772b6b296b9859562923121303210219772b6b296927121303210219772b6b296927121303210219772b6b296927172b6b296927172b6b296927172b6b296927172b6b296b9859580903165b893b8b38787b6b985) = box12263_4_gram17_run32 :=
  run_from_eq row12263Orientation.signs 32 14 0x972121303210219772b6b296b9859562923121303210219772b6b296927121303210219772b6b296927121303210219772b6b296927172b6b296927172b6b296927172b6b296927172b6b296b9859580903165b893b8b38787b6b985 box12263_4_gram17_run0_eq (box12263_4_gram17_run32_eq)

def box12263_4_gram17 : Tree 12 := .close 46 0x972121303210219772b6b296b9859562923121303210219772b6b296927121303210219772b6b296927121303210219772b6b296927172b6b296927172b6b296927172b6b296927172b6b296b9859580903165b893b8b38787b6b985
private theorem box12263_4_gram17_checked : box12263_4_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12263_4_gram17_run (by decide +kernel)

private def box12263_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_4_gram16_right.bind (run row12263Orientation.signs 14 0x3190913093b8b98393109062903193b860b8b38787b6b985b085b083))).map Grid.toRows)
private def box12263_4_gram18_run0 : Option (Grid 12) := box12263_4_gram18_run0Rows.map Grid.ofRows
private theorem box12263_4_gram18_run0_eq : (box12263_4_gram16_right.bind (run row12263Orientation.signs 14 0x3190913093b8b98393109062903193b860b8b38787b6b985b085b083)) = box12263_4_gram18_run0 := by decide +kernel

private theorem box12263_4_gram18_run : box12263_4_gram16_right.bind (run row12263Orientation.signs 14 0x3190913093b8b98393109062903193b860b8b38787b6b985b085b083) = box12263_4_gram18_run0 :=
  box12263_4_gram18_run0_eq

def box12263_4_gram18 : Tree 12 := .close 14 0x3190913093b8b98393109062903193b860b8b38787b6b985b085b083
private theorem box12263_4_gram18_checked : box12263_4_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box12263_4_gram18_run (by decide +kernel)

def box12263_4_gram16 : Tree 12 := .split 0 0x0 8 11 (-64837470614227) box12263_4_gram17 box12263_4_gram18
private theorem box12263_4_gram16_checked : box12263_4_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box12263_4_gram16_run box12263_4_gram16_left_eq box12263_4_gram16_right_eq box12263_4_gram17_checked box12263_4_gram18_checked

def box12263_4_gram14 : Tree 12 := .split 0 0x0 6 8 (-64837470614227) box12263_4_gram15 box12263_4_gram16
private theorem box12263_4_gram14_checked : box12263_4_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_4_gram14_run box12263_4_gram14_left_eq box12263_4_gram14_right_eq box12263_4_gram15_checked box12263_4_gram16_checked

def box12263_4_gram4 : Tree 12 := .split 11 0x84908193934195804310904140314310403143104031 8 11 (-111770001300544) box12263_4_gram5 box12263_4_gram14
private theorem box12263_4_gram4_checked : box12263_4_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_4_gram4_run box12263_4_gram4_left_eq box12263_4_gram4_right_eq box12263_4_gram5_checked box12263_4_gram14_checked

def box12263_4_gram0 : Tree 12 := .split 16 0x927121303210213032102130321043912130321072b6b976a974917421303210 6 8 (-111770001300544) box12263_4_gram1 box12263_4_gram4
private theorem box12263_4_gram0_checked : box12263_4_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_4_start = true :=
  Tree.checkToFrom_split_eq box12263_4_gram0_run box12263_4_gram0_left_eq box12263_4_gram0_right_eq box12263_4_gram1_checked box12263_4_gram4_checked

def box12263_4 : CoherenceTree 12 := .box box12263_4_gram0

theorem box12263_4_checked : box12263_4.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12263_4_gram0)
    box12263_4_start_eq box12263_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
