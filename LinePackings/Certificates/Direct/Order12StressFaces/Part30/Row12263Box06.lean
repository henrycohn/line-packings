module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12263_6_start : Option (Grid 12) := box12263_6_startRows.map Grid.ofRows
private theorem box12263_6_start_eq : (some (angleStart row12263Pattern row12263Cuts (206004498580110, 206373934487043))) = box12263_6_start := by decide +kernel

private def box12263_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_start.bind (run row12263Orientation.signs 21 0x92714031213043103210403121303210213032102130321043912130321072b6b976a974917421303210))).map Grid.toRows)
private def box12263_6_gram0_run0 : Option (Grid 12) := box12263_6_gram0_run0Rows.map Grid.ofRows
private theorem box12263_6_gram0_run0_eq : (box12263_6_start.bind (run row12263Orientation.signs 21 0x92714031213043103210403121303210213032102130321043912130321072b6b976a974917421303210)) = box12263_6_gram0_run0 := by decide +kernel

private theorem box12263_6_gram0_run : box12263_6_start.bind (run row12263Orientation.signs 21 0x92714031213043103210403121303210213032102130321043912130321072b6b976a974917421303210) = box12263_6_gram0_run0 :=
  box12263_6_gram0_run0_eq

private def box12263_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram0_run0 0 0 6 8 (-113219021286511) false).map Grid.toRows)
private def box12263_6_gram0_left : Option (Grid 12) := box12263_6_gram0_leftRows.map Grid.ofRows
private theorem box12263_6_gram0_left_eq : splitChild? row12263Orientation.signs box12263_6_gram0_run0 0 0 6 8 (-113219021286511) false = box12263_6_gram0_left := by decide +kernel

private def box12263_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram0_run0 0 0 6 8 (-113219021286511) true).map Grid.toRows)
private def box12263_6_gram0_right : Option (Grid 12) := box12263_6_gram0_rightRows.map Grid.ofRows
private theorem box12263_6_gram0_right_eq : splitChild? row12263Orientation.signs box12263_6_gram0_run0 0 0 6 8 (-113219021286511) true = box12263_6_gram0_right := by decide +kernel

private def box12263_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram0_left.bind (run row12263Orientation.signs 24 0x328082969271213032808296927121303280829692712130328082969271958021309041403132804310829640314310))).map Grid.toRows)
private def box12263_6_gram1_run0 : Option (Grid 12) := box12263_6_gram1_run0Rows.map Grid.ofRows
private theorem box12263_6_gram1_run0_eq : (box12263_6_gram0_left.bind (run row12263Orientation.signs 24 0x328082969271213032808296927121303280829692712130328082969271958021309041403132804310829640314310)) = box12263_6_gram1_run0 := by decide +kernel

private theorem box12263_6_gram1_run : box12263_6_gram0_left.bind (run row12263Orientation.signs 24 0x328082969271213032808296927121303280829692712130328082969271958021309041403132804310829640314310) = box12263_6_gram1_run0 :=
  box12263_6_gram1_run0_eq

private def box12263_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram1_run0 0 0 8 11 (-113219021286511) false).map Grid.toRows)
private def box12263_6_gram1_left : Option (Grid 12) := box12263_6_gram1_leftRows.map Grid.ofRows
private theorem box12263_6_gram1_left_eq : splitChild? row12263Orientation.signs box12263_6_gram1_run0 0 0 8 11 (-113219021286511) false = box12263_6_gram1_left := by decide +kernel

private def box12263_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram1_run0 0 0 8 11 (-113219021286511) true).map Grid.toRows)
private def box12263_6_gram1_right : Option (Grid 12) := box12263_6_gram1_rightRows.map Grid.ofRows
private theorem box12263_6_gram1_right_eq : splitChild? row12263Orientation.signs box12263_6_gram1_run0 0 0 8 11 (-113219021286511) true = box12263_6_gram1_right := by decide +kernel

private def box12263_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram1_left.bind (run row12263Orientation.signs 13 0x92b6b985b2859582b852927172baa2b6829682b5b28592712130))).map Grid.toRows)
private def box12263_6_gram2_run0 : Option (Grid 12) := box12263_6_gram2_run0Rows.map Grid.ofRows
private theorem box12263_6_gram2_run0_eq : (box12263_6_gram1_left.bind (run row12263Orientation.signs 13 0x92b6b985b2859582b852927172baa2b6829682b5b28592712130)) = box12263_6_gram2_run0 := by decide +kernel

private theorem box12263_6_gram2_run : box12263_6_gram1_left.bind (run row12263Orientation.signs 13 0x92b6b985b2859582b852927172baa2b6829682b5b28592712130) = box12263_6_gram2_run0 :=
  box12263_6_gram2_run0_eq

def box12263_6_gram2 : Tree 12 := .close 13 0x92b6b985b2859582b852927172baa2b6829682b5b28592712130
private theorem box12263_6_gram2_checked : box12263_6_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram2_run (by decide +kernel)

private def box12263_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram1_right.bind (run row12263Orientation.signs 10 0xb285b298b8968296b985958286b7829692712130))).map Grid.toRows)
private def box12263_6_gram3_run0 : Option (Grid 12) := box12263_6_gram3_run0Rows.map Grid.ofRows
private theorem box12263_6_gram3_run0_eq : (box12263_6_gram1_right.bind (run row12263Orientation.signs 10 0xb285b298b8968296b985958286b7829692712130)) = box12263_6_gram3_run0 := by decide +kernel

private theorem box12263_6_gram3_run : box12263_6_gram1_right.bind (run row12263Orientation.signs 10 0xb285b298b8968296b985958286b7829692712130) = box12263_6_gram3_run0 :=
  box12263_6_gram3_run0_eq

def box12263_6_gram3 : Tree 12 := .close 10 0xb285b298b8968296b985958286b7829692712130
private theorem box12263_6_gram3_checked : box12263_6_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram3_run (by decide +kernel)

def box12263_6_gram1 : Tree 12 := .split 24 0x328082969271213032808296927121303280829692712130328082969271958021309041403132804310829640314310 8 11 (-113219021286511) box12263_6_gram2 box12263_6_gram3
private theorem box12263_6_gram1_checked : box12263_6_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram1_run box12263_6_gram1_left_eq box12263_6_gram1_right_eq box12263_6_gram2_checked box12263_6_gram3_checked

private def box12263_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram0_right.bind (run row12263Orientation.signs 11 0x93419580904140314310403143104031431040314310))).map Grid.toRows)
private def box12263_6_gram4_run0 : Option (Grid 12) := box12263_6_gram4_run0Rows.map Grid.ofRows
private theorem box12263_6_gram4_run0_eq : (box12263_6_gram0_right.bind (run row12263Orientation.signs 11 0x93419580904140314310403143104031431040314310)) = box12263_6_gram4_run0 := by decide +kernel

private theorem box12263_6_gram4_run : box12263_6_gram0_right.bind (run row12263Orientation.signs 11 0x93419580904140314310403143104031431040314310) = box12263_6_gram4_run0 :=
  box12263_6_gram4_run0_eq

private def box12263_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram4_run0 0 0 8 11 (-113219021286511) false).map Grid.toRows)
private def box12263_6_gram4_left : Option (Grid 12) := box12263_6_gram4_leftRows.map Grid.ofRows
private theorem box12263_6_gram4_left_eq : splitChild? row12263Orientation.signs box12263_6_gram4_run0 0 0 8 11 (-113219021286511) false = box12263_6_gram4_left := by decide +kernel

private def box12263_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram4_run0 0 0 8 11 (-113219021286511) true).map Grid.toRows)
private def box12263_6_gram4_right : Option (Grid 12) := box12263_6_gram4_rightRows.map Grid.ofRows
private theorem box12263_6_gram4_right_eq : splitChild? row12263Orientation.signs box12263_6_gram4_run0 0 0 8 11 (-113219021286511) true = box12263_6_gram4_right := by decide +kernel

private def box12263_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_6_gram5_run0 : Option (Grid 12) := box12263_6_gram5_run0Rows.map Grid.ofRows
private theorem box12263_6_gram5_run0_eq : (box12263_6_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_6_gram5_run0 := by decide +kernel

private theorem box12263_6_gram5_run : box12263_6_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_6_gram5_run0 :=
  box12263_6_gram5_run0_eq

private def box12263_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram5_run0 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box12263_6_gram5_left : Option (Grid 12) := box12263_6_gram5_leftRows.map Grid.ofRows
private theorem box12263_6_gram5_left_eq : splitChild? row12263Orientation.signs box12263_6_gram5_run0 0 0 6 8 (-66641564686245) false = box12263_6_gram5_left := by decide +kernel

private def box12263_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram5_run0 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box12263_6_gram5_right : Option (Grid 12) := box12263_6_gram5_rightRows.map Grid.ofRows
private theorem box12263_6_gram5_right_eq : splitChild? row12263Orientation.signs box12263_6_gram5_run0 0 0 6 8 (-66641564686245) true = box12263_6_gram5_right := by decide +kernel

private def box12263_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram5_left.bind (run row12263Orientation.signs 32 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a2607292712130321072b68296a2763276b2859271213072b682963276b285927172b68296b285927172b68296b2856372927172b68296b285927172b68296927172baa2b6b2858296))).map Grid.toRows)
private def box12263_6_gram6_run0 : Option (Grid 12) := box12263_6_gram6_run0Rows.map Grid.ofRows
private theorem box12263_6_gram6_run0_eq : (box12263_6_gram5_left.bind (run row12263Orientation.signs 32 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a2607292712130321072b68296a2763276b2859271213072b682963276b285927172b68296b285927172b68296b2856372927172b68296b285927172b68296927172baa2b6b2858296)) = box12263_6_gram6_run0 := by decide +kernel

private def box12263_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram6_run0.bind (run row12263Orientation.signs 32 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a26072927121303210))).map Grid.toRows)
private def box12263_6_gram6_run32 : Option (Grid 12) := box12263_6_gram6_run32Rows.map Grid.ofRows
private theorem box12263_6_gram6_run32_eq : (box12263_6_gram6_run0.bind (run row12263Orientation.signs 32 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a26072927121303210)) = box12263_6_gram6_run32 := by decide +kernel

private def box12263_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram6_run32.bind (run row12263Orientation.signs 14 0x312032b62196928682b5b28561a4b3a26172b862a142a13242919271))).map Grid.toRows)
private def box12263_6_gram6_run64 : Option (Grid 12) := box12263_6_gram6_run64Rows.map Grid.ofRows
private theorem box12263_6_gram6_run64_eq : (box12263_6_gram6_run32.bind (run row12263Orientation.signs 14 0x312032b62196928682b5b28561a4b3a26172b862a142a13242919271)) = box12263_6_gram6_run64 := by decide +kernel

private theorem box12263_6_gram6_run : box12263_6_gram5_left.bind (run row12263Orientation.signs 78 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a2607292712130321072b68296a2763276b2859271213072b682963276b285927172b68296b285927172b68296b2856372927172b68296b285927172b68296927172baa2b6b2858296) = box12263_6_gram6_run64 :=
  run_from_eq row12263Orientation.signs 32 46 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a2607292712130321072b68296a2763276b2859271213072b682963276b285927172b68296b285927172b68296b2856372927172b68296b285927172b68296927172baa2b6b2858296 box12263_6_gram6_run0_eq (run_from_eq row12263Orientation.signs 32 14 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a26072927121303210 box12263_6_gram6_run32_eq (box12263_6_gram6_run64_eq))

def box12263_6_gram6 : Tree 12 := .close 78 0x312032b62196928682b5b28561a4b3a26172b862a142a1324291927132a061302130321064ba42ba63b7219772b632b68296b285b4a2b3a2a062a042927132802130321042ba63b7429772b682963276b285b3a2607292712130321072b68296a2763276b2859271213072b682963276b285927172b68296b285927172b68296b2856372927172b68296b285927172b68296927172baa2b6b2858296
private theorem box12263_6_gram6_checked : box12263_6_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram6_run (by decide +kernel)

private theorem box12263_6_gram7_run : box12263_6_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_6_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_6_gram5_right

private def box12263_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram5_right 0 0 8 11 (-159796477886777) false).map Grid.toRows)
private def box12263_6_gram7_left : Option (Grid 12) := box12263_6_gram7_leftRows.map Grid.ofRows
private theorem box12263_6_gram7_left_eq : splitChild? row12263Orientation.signs box12263_6_gram5_right 0 0 8 11 (-159796477886777) false = box12263_6_gram7_left := by decide +kernel

private def box12263_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram5_right 0 0 8 11 (-159796477886777) true).map Grid.toRows)
private def box12263_6_gram7_right : Option (Grid 12) := box12263_6_gram7_rightRows.map Grid.ofRows
private theorem box12263_6_gram7_right_eq : splitChild? row12263Orientation.signs box12263_6_gram5_right 0 0 8 11 (-159796477886777) true = box12263_6_gram7_right := by decide +kernel

private def box12263_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_6_gram8_run0 : Option (Grid 12) := box12263_6_gram8_run0Rows.map Grid.ofRows
private theorem box12263_6_gram8_run0_eq : (box12263_6_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_6_gram8_run0 := by decide +kernel

private theorem box12263_6_gram8_run : box12263_6_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_6_gram8_run0 :=
  box12263_6_gram8_run0_eq

private def box12263_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram8_run0 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box12263_6_gram8_left : Option (Grid 12) := box12263_6_gram8_leftRows.map Grid.ofRows
private theorem box12263_6_gram8_left_eq : splitChild? row12263Orientation.signs box12263_6_gram8_run0 0 0 6 8 (-43352836386112) false = box12263_6_gram8_left := by decide +kernel

private def box12263_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram8_run0 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box12263_6_gram8_right : Option (Grid 12) := box12263_6_gram8_rightRows.map Grid.ofRows
private theorem box12263_6_gram8_right_eq : splitChild? row12263Orientation.signs box12263_6_gram8_run0 0 0 6 8 (-43352836386112) true = box12263_6_gram8_right := by decide +kernel

private def box12263_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram8_left.bind (run row12263Orientation.signs 25 0x82b68296b285b8656582927172ba82b672b68296b286928682b5b2859271213032102197829692712130321065b821979286))).map Grid.toRows)
private def box12263_6_gram9_run0 : Option (Grid 12) := box12263_6_gram9_run0Rows.map Grid.ofRows
private theorem box12263_6_gram9_run0_eq : (box12263_6_gram8_left.bind (run row12263Orientation.signs 25 0x82b68296b285b8656582927172ba82b672b68296b286928682b5b2859271213032102197829692712130321065b821979286)) = box12263_6_gram9_run0 := by decide +kernel

private theorem box12263_6_gram9_run : box12263_6_gram8_left.bind (run row12263Orientation.signs 25 0x82b68296b285b8656582927172ba82b672b68296b286928682b5b2859271213032102197829692712130321065b821979286) = box12263_6_gram9_run0 :=
  box12263_6_gram9_run0_eq

def box12263_6_gram9 : Tree 12 := .close 25 0x82b68296b285b8656582927172ba82b672b68296b286928682b5b2859271213032102197829692712130321065b821979286
private theorem box12263_6_gram9_checked : box12263_6_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram9_run (by decide +kernel)

private theorem box12263_6_gram10_run : box12263_6_gram8_right.bind (run row12263Orientation.signs 0 0x0) = box12263_6_gram8_right :=
  run_from_zero row12263Orientation.signs 0 box12263_6_gram8_right

private def box12263_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram8_right 0 0 8 11 (-183085206186910) false).map Grid.toRows)
private def box12263_6_gram10_left : Option (Grid 12) := box12263_6_gram10_leftRows.map Grid.ofRows
private theorem box12263_6_gram10_left_eq : splitChild? row12263Orientation.signs box12263_6_gram8_right 0 0 8 11 (-183085206186910) false = box12263_6_gram10_left := by decide +kernel

private def box12263_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram8_right 0 0 8 11 (-183085206186910) true).map Grid.toRows)
private def box12263_6_gram10_right : Option (Grid 12) := box12263_6_gram10_rightRows.map Grid.ofRows
private theorem box12263_6_gram10_right_eq : splitChild? row12263Orientation.signs box12263_6_gram8_right 0 0 8 11 (-183085206186910) true = box12263_6_gram10_right := by decide +kernel

private def box12263_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram10_left.bind (run row12263Orientation.signs 5 0x8265b9859586658265b8))).map Grid.toRows)
private def box12263_6_gram11_run0 : Option (Grid 12) := box12263_6_gram11_run0Rows.map Grid.ofRows
private theorem box12263_6_gram11_run0_eq : (box12263_6_gram10_left.bind (run row12263Orientation.signs 5 0x8265b9859586658265b8)) = box12263_6_gram11_run0 := by decide +kernel

private theorem box12263_6_gram11_run : box12263_6_gram10_left.bind (run row12263Orientation.signs 5 0x8265b9859586658265b8) = box12263_6_gram11_run0 :=
  box12263_6_gram11_run0_eq

private def box12263_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram11_run0 0 0 6 8 (-31708472236045) false).map Grid.toRows)
private def box12263_6_gram11_left : Option (Grid 12) := box12263_6_gram11_leftRows.map Grid.ofRows
private theorem box12263_6_gram11_left_eq : splitChild? row12263Orientation.signs box12263_6_gram11_run0 0 0 6 8 (-31708472236045) false = box12263_6_gram11_left := by decide +kernel

private def box12263_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram11_run0 0 0 6 8 (-31708472236045) true).map Grid.toRows)
private def box12263_6_gram11_right : Option (Grid 12) := box12263_6_gram11_rightRows.map Grid.ofRows
private theorem box12263_6_gram11_right_eq : splitChild? row12263Orientation.signs box12263_6_gram11_run0 0 0 6 8 (-31708472236045) true = box12263_6_gram11_right := by decide +kernel

private def box12263_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram11_left.bind (run row12263Orientation.signs 24 0x219772b697a6b296928682b591747291927121303210a9b7219797b672b6b986b286928682b5b985a9b6b9869586b286))).map Grid.toRows)
private def box12263_6_gram12_run0 : Option (Grid 12) := box12263_6_gram12_run0Rows.map Grid.ofRows
private theorem box12263_6_gram12_run0_eq : (box12263_6_gram11_left.bind (run row12263Orientation.signs 24 0x219772b697a6b296928682b591747291927121303210a9b7219797b672b6b986b286928682b5b985a9b6b9869586b286)) = box12263_6_gram12_run0 := by decide +kernel

private theorem box12263_6_gram12_run : box12263_6_gram11_left.bind (run row12263Orientation.signs 24 0x219772b697a6b296928682b591747291927121303210a9b7219797b672b6b986b286928682b5b985a9b6b9869586b286) = box12263_6_gram12_run0 :=
  box12263_6_gram12_run0_eq

def box12263_6_gram12 : Tree 12 := .close 24 0x219772b697a6b296928682b591747291927121303210a9b7219797b672b6b986b286928682b5b985a9b6b9869586b286
private theorem box12263_6_gram12_checked : box12263_6_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram12_run (by decide +kernel)

private def box12263_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram11_right.bind (run row12263Orientation.signs 22 0x82b5b285b86582a36592927197212130321032a8a8b72197a8b697b687b672b68796b986b286928682656582))).map Grid.toRows)
private def box12263_6_gram13_run0 : Option (Grid 12) := box12263_6_gram13_run0Rows.map Grid.ofRows
private theorem box12263_6_gram13_run0_eq : (box12263_6_gram11_right.bind (run row12263Orientation.signs 22 0x82b5b285b86582a36592927197212130321032a8a8b72197a8b697b687b672b68796b986b286928682656582)) = box12263_6_gram13_run0 := by decide +kernel

private theorem box12263_6_gram13_run : box12263_6_gram11_right.bind (run row12263Orientation.signs 22 0x82b5b285b86582a36592927197212130321032a8a8b72197a8b697b687b672b68796b986b286928682656582) = box12263_6_gram13_run0 :=
  box12263_6_gram13_run0_eq

def box12263_6_gram13 : Tree 12 := .close 22 0x82b5b285b86582a36592927197212130321032a8a8b72197a8b697b687b672b68796b986b286928682656582
private theorem box12263_6_gram13_checked : box12263_6_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram13_run (by decide +kernel)

def box12263_6_gram11 : Tree 12 := .split 5 0x8265b9859586658265b8 6 8 (-31708472236045) box12263_6_gram12 box12263_6_gram13
private theorem box12263_6_gram11_checked : box12263_6_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram11_run box12263_6_gram11_left_eq box12263_6_gram11_right_eq box12263_6_gram12_checked box12263_6_gram13_checked

private def box12263_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram10_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286))).map Grid.toRows)
private def box12263_6_gram14_run0 : Option (Grid 12) := box12263_6_gram14_run0Rows.map Grid.ofRows
private theorem box12263_6_gram14_run0_eq : (box12263_6_gram10_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286)) = box12263_6_gram14_run0 := by decide +kernel

private theorem box12263_6_gram14_run : box12263_6_gram10_right.bind (run row12263Orientation.signs 10 0x312032a82197a8b672b6b28682b5a8b787b6b286) = box12263_6_gram14_run0 :=
  box12263_6_gram14_run0_eq

def box12263_6_gram14 : Tree 12 := .close 10 0x312032a82197a8b672b6b28682b5a8b787b6b286
private theorem box12263_6_gram14_checked : box12263_6_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram14_run (by decide +kernel)

def box12263_6_gram10 : Tree 12 := .split 0 0x0 8 11 (-183085206186910) box12263_6_gram11 box12263_6_gram14
private theorem box12263_6_gram10_checked : box12263_6_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram10_run box12263_6_gram10_left_eq box12263_6_gram10_right_eq box12263_6_gram11_checked box12263_6_gram14_checked

def box12263_6_gram8 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-43352836386112) box12263_6_gram9 box12263_6_gram10
private theorem box12263_6_gram8_checked : box12263_6_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram8_run box12263_6_gram8_left_eq box12263_6_gram8_right_eq box12263_6_gram9_checked box12263_6_gram10_checked

private def box12263_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram7_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_6_gram15_run0 : Option (Grid 12) := box12263_6_gram15_run0Rows.map Grid.ofRows
private theorem box12263_6_gram15_run0_eq : (box12263_6_gram7_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6)) = box12263_6_gram15_run0 := by decide +kernel

private theorem box12263_6_gram15_run : box12263_6_gram7_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6) = box12263_6_gram15_run0 :=
  box12263_6_gram15_run0_eq

private def box12263_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram15_run0 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box12263_6_gram15_left : Option (Grid 12) := box12263_6_gram15_leftRows.map Grid.ofRows
private theorem box12263_6_gram15_left_eq : splitChild? row12263Orientation.signs box12263_6_gram15_run0 0 0 6 8 (-43352836386112) false = box12263_6_gram15_left := by decide +kernel

private def box12263_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram15_run0 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box12263_6_gram15_right : Option (Grid 12) := box12263_6_gram15_rightRows.map Grid.ofRows
private theorem box12263_6_gram15_right_eq : splitChild? row12263Orientation.signs box12263_6_gram15_run0 0 0 6 8 (-43352836386112) true = box12263_6_gram15_right := by decide +kernel

private def box12263_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram15_left.bind (run row12263Orientation.signs 31 0x219792b672b6b296928682b5b285917482a3927121303210219772b6b9a697a6a986b286928682b5a9b6b2969271a9b772b6b296b985958665b865a8a8b6))).map Grid.toRows)
private def box12263_6_gram16_run0 : Option (Grid 12) := box12263_6_gram16_run0Rows.map Grid.ofRows
private theorem box12263_6_gram16_run0_eq : (box12263_6_gram15_left.bind (run row12263Orientation.signs 31 0x219792b672b6b296928682b5b285917482a3927121303210219772b6b9a697a6a986b286928682b5a9b6b2969271a9b772b6b296b985958665b865a8a8b6)) = box12263_6_gram16_run0 := by decide +kernel

private theorem box12263_6_gram16_run : box12263_6_gram15_left.bind (run row12263Orientation.signs 31 0x219792b672b6b296928682b5b285917482a3927121303210219772b6b9a697a6a986b286928682b5a9b6b2969271a9b772b6b296b985958665b865a8a8b6) = box12263_6_gram16_run0 :=
  box12263_6_gram16_run0_eq

def box12263_6_gram16 : Tree 12 := .close 31 0x219792b672b6b296928682b5b285917482a3927121303210219772b6b9a697a6a986b286928682b5a9b6b2969271a9b772b6b296b985958665b865a8a8b6
private theorem box12263_6_gram16_checked : box12263_6_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram16_run (by decide +kernel)

private def box12263_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram15_right.bind (run row12263Orientation.signs 15 0xb28682b5b28582a33210219772b6b296b9859271a8b672b69586b2868265))).map Grid.toRows)
private def box12263_6_gram17_run0 : Option (Grid 12) := box12263_6_gram17_run0Rows.map Grid.ofRows
private theorem box12263_6_gram17_run0_eq : (box12263_6_gram15_right.bind (run row12263Orientation.signs 15 0xb28682b5b28582a33210219772b6b296b9859271a8b672b69586b2868265)) = box12263_6_gram17_run0 := by decide +kernel

private theorem box12263_6_gram17_run : box12263_6_gram15_right.bind (run row12263Orientation.signs 15 0xb28682b5b28582a33210219772b6b296b9859271a8b672b69586b2868265) = box12263_6_gram17_run0 :=
  box12263_6_gram17_run0_eq

def box12263_6_gram17 : Tree 12 := .close 15 0xb28682b5b28582a33210219772b6b296b9859271a8b672b69586b2868265
private theorem box12263_6_gram17_checked : box12263_6_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram17_run (by decide +kernel)

def box12263_6_gram15 : Tree 12 := .split 5 0x65a8a8b665b8a8b787b6 6 8 (-43352836386112) box12263_6_gram16 box12263_6_gram17
private theorem box12263_6_gram15_checked : box12263_6_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram15_run box12263_6_gram15_left_eq box12263_6_gram15_right_eq box12263_6_gram16_checked box12263_6_gram17_checked

def box12263_6_gram7 : Tree 12 := .split 0 0x0 8 11 (-159796477886777) box12263_6_gram8 box12263_6_gram15
private theorem box12263_6_gram7_checked : box12263_6_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram7_run box12263_6_gram7_left_eq box12263_6_gram7_right_eq box12263_6_gram8_checked box12263_6_gram15_checked

def box12263_6_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-66641564686245) box12263_6_gram6 box12263_6_gram7
private theorem box12263_6_gram5_checked : box12263_6_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram5_run box12263_6_gram5_left_eq box12263_6_gram5_right_eq box12263_6_gram6_checked box12263_6_gram7_checked

private theorem box12263_6_gram18_run : box12263_6_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_6_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_6_gram4_right

private def box12263_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram4_right 0 0 6 8 (-66641564686245) false).map Grid.toRows)
private def box12263_6_gram18_left : Option (Grid 12) := box12263_6_gram18_leftRows.map Grid.ofRows
private theorem box12263_6_gram18_left_eq : splitChild? row12263Orientation.signs box12263_6_gram4_right 0 0 6 8 (-66641564686245) false = box12263_6_gram18_left := by decide +kernel

private def box12263_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram4_right 0 0 6 8 (-66641564686245) true).map Grid.toRows)
private def box12263_6_gram18_right : Option (Grid 12) := box12263_6_gram18_rightRows.map Grid.ofRows
private theorem box12263_6_gram18_right_eq : splitChild? row12263Orientation.signs box12263_6_gram4_right 0 0 6 8 (-66641564686245) true = box12263_6_gram18_right := by decide +kernel

private def box12263_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram18_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896))).map Grid.toRows)
private def box12263_6_gram19_run0 : Option (Grid 12) := box12263_6_gram19_run0Rows.map Grid.ofRows
private theorem box12263_6_gram19_run0_eq : (box12263_6_gram18_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896)) = box12263_6_gram19_run0 := by decide +kernel

private theorem box12263_6_gram19_run : box12263_6_gram18_left.bind (run row12263Orientation.signs 7 0xb8a687a6a8b6b8a6a8b787b6a896) = box12263_6_gram19_run0 :=
  box12263_6_gram19_run0_eq

private def box12263_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram19_run0 0 0 8 11 (-83598196262467) false).map Grid.toRows)
private def box12263_6_gram19_left : Option (Grid 12) := box12263_6_gram19_leftRows.map Grid.ofRows
private theorem box12263_6_gram19_left_eq : splitChild? row12263Orientation.signs box12263_6_gram19_run0 0 0 8 11 (-83598196262467) false = box12263_6_gram19_left := by decide +kernel

private def box12263_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram19_run0 0 0 8 11 (-83598196262467) true).map Grid.toRows)
private def box12263_6_gram19_right : Option (Grid 12) := box12263_6_gram19_rightRows.map Grid.ofRows
private theorem box12263_6_gram19_right_eq : splitChild? row12263Orientation.signs box12263_6_gram19_run0 0 0 8 11 (-83598196262467) true = box12263_6_gram19_right := by decide +kernel

private def box12263_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram19_left.bind (run row12263Orientation.signs 6 0xb986b985956286b965b8b985))).map Grid.toRows)
private def box12263_6_gram20_run0 : Option (Grid 12) := box12263_6_gram20_run0Rows.map Grid.ofRows
private theorem box12263_6_gram20_run0_eq : (box12263_6_gram19_left.bind (run row12263Orientation.signs 6 0xb986b985956286b965b8b985)) = box12263_6_gram20_run0 := by decide +kernel

private theorem box12263_6_gram20_run : box12263_6_gram19_left.bind (run row12263Orientation.signs 6 0xb986b985956286b965b8b985) = box12263_6_gram20_run0 :=
  box12263_6_gram20_run0_eq

def box12263_6_gram20 : Tree 12 := .close 6 0xb986b985956286b965b8b985
private theorem box12263_6_gram20_checked : box12263_6_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram20_run (by decide +kernel)

private def box12263_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram19_right.bind (run row12263Orientation.signs 10 0xa49884b7b497a9b6a8b697b687b6b896b986b985))).map Grid.toRows)
private def box12263_6_gram21_run0 : Option (Grid 12) := box12263_6_gram21_run0Rows.map Grid.ofRows
private theorem box12263_6_gram21_run0_eq : (box12263_6_gram19_right.bind (run row12263Orientation.signs 10 0xa49884b7b497a9b6a8b697b687b6b896b986b985)) = box12263_6_gram21_run0 := by decide +kernel

private theorem box12263_6_gram21_run : box12263_6_gram19_right.bind (run row12263Orientation.signs 10 0xa49884b7b497a9b6a8b697b687b6b896b986b985) = box12263_6_gram21_run0 :=
  box12263_6_gram21_run0_eq

def box12263_6_gram21 : Tree 12 := .close 10 0xa49884b7b497a9b6a8b697b687b6b896b986b985
private theorem box12263_6_gram21_checked : box12263_6_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram21_run (by decide +kernel)

def box12263_6_gram19 : Tree 12 := .split 7 0xb8a687a6a8b6b8a6a8b787b6a896 8 11 (-83598196262467) box12263_6_gram20 box12263_6_gram21
private theorem box12263_6_gram19_checked : box12263_6_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram19_run box12263_6_gram19_left_eq box12263_6_gram19_right_eq box12263_6_gram20_checked box12263_6_gram21_checked

private def box12263_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram18_right.bind (run row12263Orientation.signs 6 0xb2a5a586a8b6a8b787b6a896))).map Grid.toRows)
private def box12263_6_gram22_run0 : Option (Grid 12) := box12263_6_gram22_run0Rows.map Grid.ofRows
private theorem box12263_6_gram22_run0_eq : (box12263_6_gram18_right.bind (run row12263Orientation.signs 6 0xb2a5a586a8b6a8b787b6a896)) = box12263_6_gram22_run0 := by decide +kernel

private theorem box12263_6_gram22_run : box12263_6_gram18_right.bind (run row12263Orientation.signs 6 0xb2a5a586a8b6a8b787b6a896) = box12263_6_gram22_run0 :=
  box12263_6_gram22_run0_eq

private def box12263_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram22_run0 0 0 8 11 (-66641564686245) false).map Grid.toRows)
private def box12263_6_gram22_left : Option (Grid 12) := box12263_6_gram22_leftRows.map Grid.ofRows
private theorem box12263_6_gram22_left_eq : splitChild? row12263Orientation.signs box12263_6_gram22_run0 0 0 8 11 (-66641564686245) false = box12263_6_gram22_left := by decide +kernel

private def box12263_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram22_run0 0 0 8 11 (-66641564686245) true).map Grid.toRows)
private def box12263_6_gram22_right : Option (Grid 12) := box12263_6_gram22_rightRows.map Grid.ofRows
private theorem box12263_6_gram22_right_eq : splitChild? row12263Orientation.signs box12263_6_gram22_run0 0 0 8 11 (-66641564686245) true = box12263_6_gram22_right := by decide +kernel

private def box12263_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram22_left.bind (run row12263Orientation.signs 11 0xa9b782b5b9859580b183903165b893b8b38787b6b985))).map Grid.toRows)
private def box12263_6_gram23_run0 : Option (Grid 12) := box12263_6_gram23_run0Rows.map Grid.ofRows
private theorem box12263_6_gram23_run0_eq : (box12263_6_gram22_left.bind (run row12263Orientation.signs 11 0xa9b782b5b9859580b183903165b893b8b38787b6b985)) = box12263_6_gram23_run0 := by decide +kernel

private theorem box12263_6_gram23_run : box12263_6_gram22_left.bind (run row12263Orientation.signs 11 0xa9b782b5b9859580b183903165b893b8b38787b6b985) = box12263_6_gram23_run0 :=
  box12263_6_gram23_run0_eq

private def box12263_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram23_run0 0 0 6 8 (-43352836386112) false).map Grid.toRows)
private def box12263_6_gram23_left : Option (Grid 12) := box12263_6_gram23_leftRows.map Grid.ofRows
private theorem box12263_6_gram23_left_eq : splitChild? row12263Orientation.signs box12263_6_gram23_run0 0 0 6 8 (-43352836386112) false = box12263_6_gram23_left := by decide +kernel

private def box12263_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_6_gram23_run0 0 0 6 8 (-43352836386112) true).map Grid.toRows)
private def box12263_6_gram23_right : Option (Grid 12) := box12263_6_gram23_rightRows.map Grid.ofRows
private theorem box12263_6_gram23_right_eq : splitChild? row12263Orientation.signs box12263_6_gram23_run0 0 0 6 8 (-43352836386112) true = box12263_6_gram23_right := by decide +kernel

private def box12263_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram23_left.bind (run row12263Orientation.signs 7 0xb698b896b985956265b8b8a6a896))).map Grid.toRows)
private def box12263_6_gram24_run0 : Option (Grid 12) := box12263_6_gram24_run0Rows.map Grid.ofRows
private theorem box12263_6_gram24_run0_eq : (box12263_6_gram23_left.bind (run row12263Orientation.signs 7 0xb698b896b985956265b8b8a6a896)) = box12263_6_gram24_run0 := by decide +kernel

private theorem box12263_6_gram24_run : box12263_6_gram23_left.bind (run row12263Orientation.signs 7 0xb698b896b985956265b8b8a6a896) = box12263_6_gram24_run0 :=
  box12263_6_gram24_run0_eq

def box12263_6_gram24 : Tree 12 := .close 7 0xb698b896b985956265b8b8a6a896
private theorem box12263_6_gram24_checked : box12263_6_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12263_6_gram24_run (by decide +kernel)

private def box12263_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram23_right.bind (run row12263Orientation.signs 32 0x91727162973272917261923121306120321061b993b8b197219772b697a6b296b985603292712130321061b7b1972197a9b672b6b296a9869586b985927165b863b8b38787b672b69586b2868265))).map Grid.toRows)
private def box12263_6_gram25_run0 : Option (Grid 12) := box12263_6_gram25_run0Rows.map Grid.ofRows
private theorem box12263_6_gram25_run0_eq : (box12263_6_gram23_right.bind (run row12263Orientation.signs 32 0x91727162973272917261923121306120321061b993b8b197219772b697a6b296b985603292712130321061b7b1972197a9b672b6b296a9869586b985927165b863b8b38787b672b69586b2868265)) = box12263_6_gram25_run0 := by decide +kernel

private def box12263_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram25_run0.bind (run row12263Orientation.signs 7 0x9172716297327291726192312130))).map Grid.toRows)
private def box12263_6_gram25_run32 : Option (Grid 12) := box12263_6_gram25_run32Rows.map Grid.ofRows
private theorem box12263_6_gram25_run32_eq : (box12263_6_gram25_run0.bind (run row12263Orientation.signs 7 0x9172716297327291726192312130)) = box12263_6_gram25_run32 := by decide +kernel

private theorem box12263_6_gram25_run : box12263_6_gram23_right.bind (run row12263Orientation.signs 39 0x91727162973272917261923121306120321061b993b8b197219772b697a6b296b985603292712130321061b7b1972197a9b672b6b296a9869586b985927165b863b8b38787b672b69586b2868265) = box12263_6_gram25_run32 :=
  run_from_eq row12263Orientation.signs 32 7 0x91727162973272917261923121306120321061b993b8b197219772b697a6b296b985603292712130321061b7b1972197a9b672b6b296a9869586b985927165b863b8b38787b672b69586b2868265 box12263_6_gram25_run0_eq (box12263_6_gram25_run32_eq)

def box12263_6_gram25 : Tree 12 := .close 39 0x91727162973272917261923121306120321061b993b8b197219772b697a6b296b985603292712130321061b7b1972197a9b672b6b296a9869586b985927165b863b8b38787b672b69586b2868265
private theorem box12263_6_gram25_checked : box12263_6_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram25_run (by decide +kernel)

def box12263_6_gram23 : Tree 12 := .split 11 0xa9b782b5b9859580b183903165b893b8b38787b6b985 6 8 (-43352836386112) box12263_6_gram24 box12263_6_gram25
private theorem box12263_6_gram23_checked : box12263_6_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_6_gram23_run box12263_6_gram23_left_eq box12263_6_gram23_right_eq box12263_6_gram24_checked box12263_6_gram25_checked

private def box12263_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram22_right.bind (run row12263Orientation.signs 32 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5b98343917091931075baa5b790629271213075ba60b8a5b7b087709132a075ba82a6a586a083a0b29062903175b893b860b8b387a8b687b6b086b985b085b083))).map Grid.toRows)
private def box12263_6_gram26_run0 : Option (Grid 12) := box12263_6_gram26_run0Rows.map Grid.ofRows
private theorem box12263_6_gram26_run0_eq : (box12263_6_gram22_right.bind (run row12263Orientation.signs 32 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5b98343917091931075baa5b790629271213075ba60b8a5b7b087709132a075ba82a6a586a083a0b29062903175b893b860b8b387a8b687b6b086b985b085b083)) = box12263_6_gram26_run0 := by decide +kernel

private def box12263_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_6_gram26_run0.bind (run row12263Orientation.signs 16 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5))).map Grid.toRows)
private def box12263_6_gram26_run32 : Option (Grid 12) := box12263_6_gram26_run32Rows.map Grid.ofRows
private theorem box12263_6_gram26_run32_eq : (box12263_6_gram26_run0.bind (run row12263Orientation.signs 16 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5)) = box12263_6_gram26_run32 := by decide +kernel

private theorem box12263_6_gram26_run : box12263_6_gram22_right.bind (run row12263Orientation.signs 48 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5b98343917091931075baa5b790629271213075ba60b8a5b7b087709132a075ba82a6a586a083a0b29062903175b893b860b8b387a8b687b6b086b985b085b083) = box12263_6_gram26_run32 :=
  run_from_eq row12263Orientation.signs 32 16 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5b98343917091931075baa5b790629271213075ba60b8a5b7b087709132a075ba82a6a586a083a0b29062903175b893b860b8b387a8b687b6b086b985b085b083 box12263_6_gram26_run0_eq (box12263_6_gram26_run32_eq)

def box12263_6_gram26 : Tree 12 := .close 48 0x80a484a08490a086a0b550a290629031403193b892b860b8a5b7b07682b5b2a5b98343917091931075baa5b790629271213075ba60b8a5b7b087709132a075ba82a6a586a083a0b29062903175b893b860b8b387a8b687b6b086b985b085b083
private theorem box12263_6_gram26_checked : box12263_6_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box12263_6_gram26_run (by decide +kernel)

def box12263_6_gram22 : Tree 12 := .split 6 0xb2a5a586a8b6a8b787b6a896 8 11 (-66641564686245) box12263_6_gram23 box12263_6_gram26
private theorem box12263_6_gram22_checked : box12263_6_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram22_run box12263_6_gram22_left_eq box12263_6_gram22_right_eq box12263_6_gram23_checked box12263_6_gram26_checked

def box12263_6_gram18 : Tree 12 := .split 0 0x0 6 8 (-66641564686245) box12263_6_gram19 box12263_6_gram22
private theorem box12263_6_gram18_checked : box12263_6_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram18_run box12263_6_gram18_left_eq box12263_6_gram18_right_eq box12263_6_gram19_checked box12263_6_gram22_checked

def box12263_6_gram4 : Tree 12 := .split 11 0x93419580904140314310403143104031431040314310 8 11 (-113219021286511) box12263_6_gram5 box12263_6_gram18
private theorem box12263_6_gram4_checked : box12263_6_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_6_gram4_run box12263_6_gram4_left_eq box12263_6_gram4_right_eq box12263_6_gram5_checked box12263_6_gram18_checked

def box12263_6_gram0 : Tree 12 := .split 21 0x92714031213043103210403121303210213032102130321043912130321072b6b976a974917421303210 6 8 (-113219021286511) box12263_6_gram1 box12263_6_gram4
private theorem box12263_6_gram0_checked : box12263_6_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_6_start = true :=
  Tree.checkToFrom_split_eq box12263_6_gram0_run box12263_6_gram0_left_eq box12263_6_gram0_right_eq box12263_6_gram1_checked box12263_6_gram4_checked

def box12263_6 : CoherenceTree 12 := .box box12263_6_gram0

theorem box12263_6_checked : box12263_6.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12263_6_gram0)
    box12263_6_start_eq box12263_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
