module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5375_13_start : Option (Grid 12) := box5375_13_startRows.map Grid.ofRows
private theorem box5375_13_start_eq : (some (angleStart row5375Pattern row5375Cuts (208590549928640, 208959985835573))) = box5375_13_start := by decide +kernel

private def box5375_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_start.bind (run row5375Orientation.signs 8 0xb37676b3b4a874a8b073516365723261403121305120))).map Grid.toRows)
private def box5375_13_gram0_run0 : Option (Grid 12) := box5375_13_gram0_run0Rows.map Grid.ofRows
private theorem box5375_13_gram0_run0_eq : (box5375_13_start.bind (run row5375Orientation.signs 8 0xb37676b3b4a874a8b073516365723261403121305120)) = box5375_13_gram0_run0 := by decide +kernel

private def box5375_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram0_run0.bind (run row5375Orientation.signs 3 0xb37676b3b4a8))).map Grid.toRows)
private def box5375_13_gram0_run8 : Option (Grid 12) := box5375_13_gram0_run8Rows.map Grid.ofRows
private theorem box5375_13_gram0_run8_eq : (box5375_13_gram0_run0.bind (run row5375Orientation.signs 3 0xb37676b3b4a8)) = box5375_13_gram0_run8 := by decide +kernel

private theorem box5375_13_gram0_run : box5375_13_start.bind (run row5375Orientation.signs 11 0xb37676b3b4a874a8b073516365723261403121305120) = box5375_13_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0xb37676b3b4a874a8b073516365723261403121305120 box5375_13_gram0_run0_eq (box5375_13_gram0_run8_eq)

private def box5375_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram0_run8 0 0 6 8 (-118321138968951) false).map Grid.toRows)
private def box5375_13_gram0_left : Option (Grid 12) := box5375_13_gram0_leftRows.map Grid.ofRows
private theorem box5375_13_gram0_left_eq : splitChild? row5375Orientation.signs box5375_13_gram0_run8 0 0 6 8 (-118321138968951) false = box5375_13_gram0_left := by decide +kernel

private def box5375_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram0_run8 0 0 6 8 (-118321138968951) true).map Grid.toRows)
private def box5375_13_gram0_right : Option (Grid 12) := box5375_13_gram0_rightRows.map Grid.ofRows
private theorem box5375_13_gram0_right_eq : splitChild? row5375Orientation.signs box5375_13_gram0_run8 0 0 6 8 (-118321138968951) true = box5375_13_gram0_right := by decide +kernel

private def box5375_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130a687326121303210))).map Grid.toRows)
private def box5375_13_gram1_run0 : Option (Grid 12) := box5375_13_gram1_run0Rows.map Grid.ofRows
private theorem box5375_13_gram1_run0_eq : (box5375_13_gram0_left.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130a687326121303210)) = box5375_13_gram1_run0 := by decide +kernel

private def box5375_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram1_run0.bind (run row5375Orientation.signs 7 0x6032213032103261213032103261))).map Grid.toRows)
private def box5375_13_gram1_run8 : Option (Grid 12) := box5375_13_gram1_run8Rows.map Grid.ofRows
private theorem box5375_13_gram1_run8_eq : (box5375_13_gram1_run0.bind (run row5375Orientation.signs 7 0x6032213032103261213032103261)) = box5375_13_gram1_run8 := by decide +kernel

private theorem box5375_13_gram1_run : box5375_13_gram0_left.bind (run row5375Orientation.signs 15 0x60322130321032612130321032612130321032612130a687326121303210) = box5375_13_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x60322130321032612130321032612130321032612130a687326121303210 box5375_13_gram1_run0_eq (box5375_13_gram1_run8_eq)

private def box5375_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram1_run8 0 0 10 11 (-102778817596736) false).map Grid.toRows)
private def box5375_13_gram1_left : Option (Grid 12) := box5375_13_gram1_leftRows.map Grid.ofRows
private theorem box5375_13_gram1_left_eq : splitChild? row5375Orientation.signs box5375_13_gram1_run8 0 0 10 11 (-102778817596736) false = box5375_13_gram1_left := by decide +kernel

private def box5375_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram1_run8 0 0 10 11 (-102778817596736) true).map Grid.toRows)
private def box5375_13_gram1_right : Option (Grid 12) := box5375_13_gram1_rightRows.map Grid.ofRows
private theorem box5375_13_gram1_right_eq : splitChild? row5375Orientation.signs box5375_13_gram1_run8 0 0 10 11 (-102778817596736) true = box5375_13_gram1_right := by decide +kernel

private def box5375_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram1_left.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b976b8ba8774a5a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_13_gram2_run0 : Option (Grid 12) := box5375_13_gram2_run0Rows.map Grid.ofRows
private theorem box5375_13_gram2_run0_eq : (box5375_13_gram1_left.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b976b8ba8774a5a4b9b7a9b4a9b5a8b4a8)) = box5375_13_gram2_run0 := by decide +kernel

private def box5375_13_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram2_run0.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b9))).map Grid.toRows)
private def box5375_13_gram2_run8 : Option (Grid 12) := box5375_13_gram2_run8Rows.map Grid.ofRows
private theorem box5375_13_gram2_run8_eq : (box5375_13_gram2_run0.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b9)) = box5375_13_gram2_run8 := by decide +kernel

private def box5375_13_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram2_run8.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174))).map Grid.toRows)
private def box5375_13_gram2_run16 : Option (Grid 12) := box5375_13_gram2_run16Rows.map Grid.ofRows
private theorem box5375_13_gram2_run16_eq : (box5375_13_gram2_run8.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174)) = box5375_13_gram2_run16 := by decide +kernel

private def box5375_13_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram2_run16.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174))).map Grid.toRows)
private def box5375_13_gram2_run24 : Option (Grid 12) := box5375_13_gram2_run24Rows.map Grid.ofRows
private theorem box5375_13_gram2_run24_eq : (box5375_13_gram2_run16.bind (run row5375Orientation.signs 8 0x6541652151b771b5b1848154b15351625142654142a882a551848174)) = box5375_13_gram2_run24 := by decide +kernel

private def box5375_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram2_run24.bind (run row5375Orientation.signs 6 0x6541652151b771b5b1848154))).map Grid.toRows)
private def box5375_13_gram2_run32 : Option (Grid 12) := box5375_13_gram2_run32Rows.map Grid.ofRows
private theorem box5375_13_gram2_run32_eq : (box5375_13_gram2_run24.bind (run row5375Orientation.signs 6 0x6541652151b771b5b1848154)) = box5375_13_gram2_run32 := by decide +kernel

private theorem box5375_13_gram2_run : box5375_13_gram1_left.bind (run row5375Orientation.signs 38 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b976b8ba8774a5a4b9b7a9b4a9b5a8b4a8) = box5375_13_gram2_run32 :=
  run_from_eq row5375Orientation.signs 8 30 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b976b8ba8774a5a4b9b7a9b4a9b5a8b4a8 box5375_13_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 22 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b9 box5375_13_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 14 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174 box5375_13_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 6 0x6541652151b771b5b1848154b15351625142654142a882a551848174 box5375_13_gram2_run24_eq (box5375_13_gram2_run32_eq))))

def box5375_13_gram2 : Tree 12 := .close 38 0x6541652151b771b5b1848154b15351625142654142a882a551848174a254b1545142425174a8427551848174a4b964b874a854a886b765b7ba84a4b976b8ba8774a5a4b9b7a9b4a9b5a8b4a8
private theorem box5375_13_gram2_checked : box5375_13_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram2_run (by decide +kernel)

private def box5375_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8))).map Grid.toRows)
private def box5375_13_gram3_run0 : Option (Grid 12) := box5375_13_gram3_run0Rows.map Grid.ofRows
private theorem box5375_13_gram3_run0_eq : (box5375_13_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8)) = box5375_13_gram3_run0 := by decide +kernel

private theorem box5375_13_gram3_run : box5375_13_gram1_right.bind (run row5375Orientation.signs 2 0x65a776b8) = box5375_13_gram3_run0 :=
  box5375_13_gram3_run0_eq

private def box5375_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram3_run0 0 0 6 8 (-163640562402262) false).map Grid.toRows)
private def box5375_13_gram3_left : Option (Grid 12) := box5375_13_gram3_leftRows.map Grid.ofRows
private theorem box5375_13_gram3_left_eq : splitChild? row5375Orientation.signs box5375_13_gram3_run0 0 0 6 8 (-163640562402262) false = box5375_13_gram3_left := by decide +kernel

private def box5375_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram3_run0 0 0 6 8 (-163640562402262) true).map Grid.toRows)
private def box5375_13_gram3_right : Option (Grid 12) := box5375_13_gram3_rightRows.map Grid.ofRows
private theorem box5375_13_gram3_right_eq : splitChild? row5375Orientation.signs box5375_13_gram3_run0 0 0 6 8 (-163640562402262) true = box5375_13_gram3_right := by decide +kernel

private def box5375_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram3_left.bind (run row5375Orientation.signs 8 0x8063607276a8a6b7a687807676838362))).map Grid.toRows)
private def box5375_13_gram4_run0 : Option (Grid 12) := box5375_13_gram4_run0Rows.map Grid.ofRows
private theorem box5375_13_gram4_run0_eq : (box5375_13_gram3_left.bind (run row5375Orientation.signs 8 0x8063607276a8a6b7a687807676838362)) = box5375_13_gram4_run0 := by decide +kernel

private theorem box5375_13_gram4_run : box5375_13_gram3_left.bind (run row5375Orientation.signs 8 0x8063607276a8a6b7a687807676838362) = box5375_13_gram4_run0 :=
  box5375_13_gram4_run0_eq

def box5375_13_gram4 : Tree 12 := .close 8 0x8063607276a8a6b7a687807676838362
private theorem box5375_13_gram4_checked : box5375_13_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram4_run (by decide +kernel)

private theorem box5375_13_gram5_run : box5375_13_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_13_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_13_gram3_right

private def box5375_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram3_right 0 0 10 11 (-65230554849532) false).map Grid.toRows)
private def box5375_13_gram5_left : Option (Grid 12) := box5375_13_gram5_leftRows.map Grid.ofRows
private theorem box5375_13_gram5_left_eq : splitChild? row5375Orientation.signs box5375_13_gram3_right 0 0 10 11 (-65230554849532) false = box5375_13_gram5_left := by decide +kernel

private def box5375_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram3_right 0 0 10 11 (-65230554849532) true).map Grid.toRows)
private def box5375_13_gram5_right : Option (Grid 12) := box5375_13_gram5_rightRows.map Grid.ofRows
private theorem box5375_13_gram5_right_eq : splitChild? row5375Orientation.signs box5375_13_gram3_right 0 0 10 11 (-65230554849532) true = box5375_13_gram5_right := by decide +kernel

private def box5375_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8))).map Grid.toRows)
private def box5375_13_gram6_run0 : Option (Grid 12) := box5375_13_gram6_run0Rows.map Grid.ofRows
private theorem box5375_13_gram6_run0_eq : (box5375_13_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8)) = box5375_13_gram6_run0 := by decide +kernel

private theorem box5375_13_gram6_run : box5375_13_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0625062605265b8b5a8b5a7b7a8) = box5375_13_gram6_run0 :=
  box5375_13_gram6_run0_eq

def box5375_13_gram6 : Tree 12 := .close 8 0xb075b0625062605265b8b5a8b5a7b7a8
private theorem box5375_13_gram6_checked : box5375_13_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram6_run (by decide +kernel)

private def box5375_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7))).map Grid.toRows)
private def box5375_13_gram7_run0 : Option (Grid 12) := box5375_13_gram7_run0Rows.map Grid.ofRows
private theorem box5375_13_gram7_run0_eq : (box5375_13_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7)) = box5375_13_gram7_run0 := by decide +kernel

private theorem box5375_13_gram7_run : box5375_13_gram5_right.bind (run row5375Orientation.signs 3 0x65b8b5a8b5a7) = box5375_13_gram7_run0 :=
  box5375_13_gram7_run0_eq

def box5375_13_gram7 : Tree 12 := .close 3 0x65b8b5a8b5a7
private theorem box5375_13_gram7_checked : box5375_13_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram7_run (by decide +kernel)

def box5375_13_gram5 : Tree 12 := .split 0 0x0 10 11 (-65230554849532) box5375_13_gram6 box5375_13_gram7
private theorem box5375_13_gram5_checked : box5375_13_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram5_run box5375_13_gram5_left_eq box5375_13_gram5_right_eq box5375_13_gram6_checked box5375_13_gram7_checked

def box5375_13_gram3 : Tree 12 := .split 2 0x65a776b8 6 8 (-163640562402262) box5375_13_gram4 box5375_13_gram5
private theorem box5375_13_gram3_checked : box5375_13_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram3_run box5375_13_gram3_left_eq box5375_13_gram3_right_eq box5375_13_gram4_checked box5375_13_gram5_checked

def box5375_13_gram1 : Tree 12 := .split 15 0x60322130321032612130321032612130321032612130a687326121303210 10 11 (-102778817596736) box5375_13_gram2 box5375_13_gram3
private theorem box5375_13_gram1_checked : box5375_13_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_13_gram1_run box5375_13_gram1_left_eq box5375_13_gram1_right_eq box5375_13_gram2_checked box5375_13_gram3_checked

private def box5375_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram0_right.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_13_gram8_run0 : Option (Grid 12) := box5375_13_gram8_run0Rows.map Grid.ofRows
private theorem box5375_13_gram8_run0_eq : (box5375_13_gram0_right.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210326121303210)) = box5375_13_gram8_run0 := by decide +kernel

private def box5375_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram8_run0.bind (run row5375Orientation.signs 8 0x6032213032103261213032103261213032103261))).map Grid.toRows)
private def box5375_13_gram8_run8 : Option (Grid 12) := box5375_13_gram8_run8Rows.map Grid.ofRows
private theorem box5375_13_gram8_run8_eq : (box5375_13_gram8_run0.bind (run row5375Orientation.signs 8 0x6032213032103261213032103261213032103261)) = box5375_13_gram8_run8 := by decide +kernel

private def box5375_13_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram8_run8.bind (run row5375Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box5375_13_gram8_run16 : Option (Grid 12) := box5375_13_gram8_run16Rows.map Grid.ofRows
private theorem box5375_13_gram8_run16_eq : (box5375_13_gram8_run8.bind (run row5375Orientation.signs 2 0x60322130)) = box5375_13_gram8_run16 := by decide +kernel

private theorem box5375_13_gram8_run : box5375_13_gram0_right.bind (run row5375Orientation.signs 18 0x603221303210326121303210326121303210326121303210326121303210326121303210) = box5375_13_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0x603221303210326121303210326121303210326121303210326121303210326121303210 box5375_13_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 2 0x6032213032103261213032103261213032103261 box5375_13_gram8_run8_eq (box5375_13_gram8_run16_eq))

private def box5375_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram8_run16 0 0 10 11 (-102778817596736) false).map Grid.toRows)
private def box5375_13_gram8_left : Option (Grid 12) := box5375_13_gram8_leftRows.map Grid.ofRows
private theorem box5375_13_gram8_left_eq : splitChild? row5375Orientation.signs box5375_13_gram8_run16 0 0 10 11 (-102778817596736) false = box5375_13_gram8_left := by decide +kernel

private def box5375_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram8_run16 0 0 10 11 (-102778817596736) true).map Grid.toRows)
private def box5375_13_gram8_right : Option (Grid 12) := box5375_13_gram8_rightRows.map Grid.ofRows
private theorem box5375_13_gram8_right_eq : splitChild? row5375Orientation.signs box5375_13_gram8_run16 0 0 10 11 (-102778817596736) true = box5375_13_gram8_right := by decide +kernel

private def box5375_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram8_left.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9ba8774a5a4b9b7a9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_13_gram9_run0 : Option (Grid 12) := box5375_13_gram9_run0Rows.map Grid.ofRows
private theorem box5375_13_gram9_run0_eq : (box5375_13_gram8_left.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9ba8774a5a4b9b7a9b4a965b8b5a8b4a8)) = box5375_13_gram9_run0 := by decide +kernel

private def box5375_13_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram9_run0.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9))).map Grid.toRows)
private def box5375_13_gram9_run8 : Option (Grid 12) := box5375_13_gram9_run8Rows.map Grid.ofRows
private theorem box5375_13_gram9_run8_eq : (box5375_13_gram9_run0.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9)) = box5375_13_gram9_run8 := by decide +kernel

private def box5375_13_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram9_run8.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b15451428261))).map Grid.toRows)
private def box5375_13_gram9_run16 : Option (Grid 12) := box5375_13_gram9_run16Rows.map Grid.ofRows
private theorem box5375_13_gram9_run16_eq : (box5375_13_gram9_run8.bind (run row5375Orientation.signs 8 0xb561652151b751b671b5b153514242a8a254b15451428261)) = box5375_13_gram9_run16 := by decide +kernel

private def box5375_13_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram9_run16.bind (run row5375Orientation.signs 4 0xb561652151b751b6))).map Grid.toRows)
private def box5375_13_gram9_run24 : Option (Grid 12) := box5375_13_gram9_run24Rows.map Grid.ofRows
private theorem box5375_13_gram9_run24_eq : (box5375_13_gram9_run16.bind (run row5375Orientation.signs 4 0xb561652151b751b6)) = box5375_13_gram9_run24 := by decide +kernel

private theorem box5375_13_gram9_run : box5375_13_gram8_left.bind (run row5375Orientation.signs 28 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9ba8774a5a4b9b7a9b4a965b8b5a8b4a8) = box5375_13_gram9_run24 :=
  run_from_eq row5375Orientation.signs 8 20 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9ba8774a5a4b9b7a9b4a965b8b5a8b4a8 box5375_13_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 12 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9 box5375_13_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 4 0xb561652151b751b671b5b153514242a8a254b15451428261 box5375_13_gram9_run16_eq (box5375_13_gram9_run24_eq)))

def box5375_13_gram9 : Tree 12 := .close 28 0xb561652151b751b671b5b153514242a8a254b1545142826142514275b1845184817474a854a8a4b9ba8774a5a4b9b7a9b4a965b8b5a8b4a8
private theorem box5375_13_gram9_checked : box5375_13_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram9_run (by decide +kernel)

private theorem box5375_13_gram10_run : box5375_13_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_13_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_13_gram8_right

private def box5375_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram8_right 0 0 6 8 (-73001715535640) false).map Grid.toRows)
private def box5375_13_gram10_left : Option (Grid 12) := box5375_13_gram10_leftRows.map Grid.ofRows
private theorem box5375_13_gram10_left_eq : splitChild? row5375Orientation.signs box5375_13_gram8_right 0 0 6 8 (-73001715535640) false = box5375_13_gram10_left := by decide +kernel

private def box5375_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram8_right 0 0 6 8 (-73001715535640) true).map Grid.toRows)
private def box5375_13_gram10_right : Option (Grid 12) := box5375_13_gram10_rightRows.map Grid.ofRows
private theorem box5375_13_gram10_right_eq : splitChild? row5375Orientation.signs box5375_13_gram8_right 0 0 6 8 (-73001715535640) true = box5375_13_gram10_right := by decide +kernel

private theorem box5375_13_gram11_run : box5375_13_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_13_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_13_gram10_left

private def box5375_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram10_left 0 0 10 11 (-65230554849532) false).map Grid.toRows)
private def box5375_13_gram11_left : Option (Grid 12) := box5375_13_gram11_leftRows.map Grid.ofRows
private theorem box5375_13_gram11_left_eq : splitChild? row5375Orientation.signs box5375_13_gram10_left 0 0 10 11 (-65230554849532) false = box5375_13_gram11_left := by decide +kernel

private def box5375_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram10_left 0 0 10 11 (-65230554849532) true).map Grid.toRows)
private def box5375_13_gram11_right : Option (Grid 12) := box5375_13_gram11_rightRows.map Grid.ofRows
private theorem box5375_13_gram11_right_eq : splitChild? row5375Orientation.signs box5375_13_gram10_left 0 0 10 11 (-65230554849532) true = box5375_13_gram11_right := by decide +kernel

private def box5375_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram11_left.bind (run row5375Orientation.signs 8 0x807383a774b5a685a153516265b8b5a896b7a3b783b7b5a7b7a8b4a8))).map Grid.toRows)
private def box5375_13_gram12_run0 : Option (Grid 12) := box5375_13_gram12_run0Rows.map Grid.ofRows
private theorem box5375_13_gram12_run0_eq : (box5375_13_gram11_left.bind (run row5375Orientation.signs 8 0x807383a774b5a685a153516265b8b5a896b7a3b783b7b5a7b7a8b4a8)) = box5375_13_gram12_run0 := by decide +kernel

private def box5375_13_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram12_run0.bind (run row5375Orientation.signs 6 0x807383a774b5a685a1535162))).map Grid.toRows)
private def box5375_13_gram12_run8 : Option (Grid 12) := box5375_13_gram12_run8Rows.map Grid.ofRows
private theorem box5375_13_gram12_run8_eq : (box5375_13_gram12_run0.bind (run row5375Orientation.signs 6 0x807383a774b5a685a1535162)) = box5375_13_gram12_run8 := by decide +kernel

private theorem box5375_13_gram12_run : box5375_13_gram11_left.bind (run row5375Orientation.signs 14 0x807383a774b5a685a153516265b8b5a896b7a3b783b7b5a7b7a8b4a8) = box5375_13_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x807383a774b5a685a153516265b8b5a896b7a3b783b7b5a7b7a8b4a8 box5375_13_gram12_run0_eq (box5375_13_gram12_run8_eq)

private def box5375_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram12_run8 0 0 6 8 (-95661427252296) false).map Grid.toRows)
private def box5375_13_gram12_left : Option (Grid 12) := box5375_13_gram12_leftRows.map Grid.ofRows
private theorem box5375_13_gram12_left_eq : splitChild? row5375Orientation.signs box5375_13_gram12_run8 0 0 6 8 (-95661427252296) false = box5375_13_gram12_left := by decide +kernel

private def box5375_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram12_run8 0 0 6 8 (-95661427252296) true).map Grid.toRows)
private def box5375_13_gram12_right : Option (Grid 12) := box5375_13_gram12_rightRows.map Grid.ofRows
private theorem box5375_13_gram12_right_eq : splitChild? row5375Orientation.signs box5375_13_gram12_run8 0 0 6 8 (-95661427252296) true = box5375_13_gram12_right := by decide +kernel

private def box5375_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram12_left.bind (run row5375Orientation.signs 8 0x604360724031431076a840755062a6b865b864b8))).map Grid.toRows)
private def box5375_13_gram13_run0 : Option (Grid 12) := box5375_13_gram13_run0Rows.map Grid.ofRows
private theorem box5375_13_gram13_run0_eq : (box5375_13_gram12_left.bind (run row5375Orientation.signs 8 0x604360724031431076a840755062a6b865b864b8)) = box5375_13_gram13_run0 := by decide +kernel

private def box5375_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram13_run0.bind (run row5375Orientation.signs 2 0x60436072))).map Grid.toRows)
private def box5375_13_gram13_run8 : Option (Grid 12) := box5375_13_gram13_run8Rows.map Grid.ofRows
private theorem box5375_13_gram13_run8_eq : (box5375_13_gram13_run0.bind (run row5375Orientation.signs 2 0x60436072)) = box5375_13_gram13_run8 := by decide +kernel

private theorem box5375_13_gram13_run : box5375_13_gram12_left.bind (run row5375Orientation.signs 10 0x604360724031431076a840755062a6b865b864b8) = box5375_13_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x604360724031431076a840755062a6b865b864b8 box5375_13_gram13_run0_eq (box5375_13_gram13_run8_eq)

def box5375_13_gram13 : Tree 12 := .close 10 0x604360724031431076a840755062a6b865b864b8
private theorem box5375_13_gram13_checked : box5375_13_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram13_run (by decide +kernel)

private def box5375_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram12_right.bind (run row5375Orientation.signs 8 0x81a6a1737163b062806276a8b2868265a6b865b8))).map Grid.toRows)
private def box5375_13_gram14_run0 : Option (Grid 12) := box5375_13_gram14_run0Rows.map Grid.ofRows
private theorem box5375_13_gram14_run0_eq : (box5375_13_gram12_right.bind (run row5375Orientation.signs 8 0x81a6a1737163b062806276a8b2868265a6b865b8)) = box5375_13_gram14_run0 := by decide +kernel

private def box5375_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram14_run0.bind (run row5375Orientation.signs 2 0x81a6a173))).map Grid.toRows)
private def box5375_13_gram14_run8 : Option (Grid 12) := box5375_13_gram14_run8Rows.map Grid.ofRows
private theorem box5375_13_gram14_run8_eq : (box5375_13_gram14_run0.bind (run row5375Orientation.signs 2 0x81a6a173)) = box5375_13_gram14_run8 := by decide +kernel

private theorem box5375_13_gram14_run : box5375_13_gram12_right.bind (run row5375Orientation.signs 10 0x81a6a1737163b062806276a8b2868265a6b865b8) = box5375_13_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x81a6a1737163b062806276a8b2868265a6b865b8 box5375_13_gram14_run0_eq (box5375_13_gram14_run8_eq)

private def box5375_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram14_run8 0 0 10 11 (-84004686223134) false).map Grid.toRows)
private def box5375_13_gram14_left : Option (Grid 12) := box5375_13_gram14_leftRows.map Grid.ofRows
private theorem box5375_13_gram14_left_eq : splitChild? row5375Orientation.signs box5375_13_gram14_run8 0 0 10 11 (-84004686223134) false = box5375_13_gram14_left := by decide +kernel

private def box5375_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram14_run8 0 0 10 11 (-84004686223134) true).map Grid.toRows)
private def box5375_13_gram14_right : Option (Grid 12) := box5375_13_gram14_rightRows.map Grid.ofRows
private theorem box5375_13_gram14_right_eq : splitChild? row5375Orientation.signs box5375_13_gram14_run8 0 0 10 11 (-84004686223134) true = box5375_13_gram14_right := by decide +kernel

private def box5375_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96baa4b9a6b865b864b8b7a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_13_gram15_run0 : Option (Grid 12) := box5375_13_gram15_run0Rows.map Grid.ofRows
private theorem box5375_13_gram15_run0_eq : (box5375_13_gram14_left.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96baa4b9a6b865b864b8b7a8b5a8b4a8a3b7)) = box5375_13_gram15_run0 := by decide +kernel

private def box5375_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96ba))).map Grid.toRows)
private def box5375_13_gram15_run8 : Option (Grid 12) := box5375_13_gram15_run8Rows.map Grid.ofRows
private theorem box5375_13_gram15_run8_eq : (box5375_13_gram15_run0.bind (run row5375Orientation.signs 8 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96ba)) = box5375_13_gram15_run8 := by decide +kernel

private def box5375_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram15_run8.bind (run row5375Orientation.signs 7 0x654164b8b4a851b75187b1a681a6))).map Grid.toRows)
private def box5375_13_gram15_run16 : Option (Grid 12) := box5375_13_gram15_run16Rows.map Grid.ofRows
private theorem box5375_13_gram15_run16_eq : (box5375_13_gram15_run8.bind (run row5375Orientation.signs 7 0x654164b8b4a851b75187b1a681a6)) = box5375_13_gram15_run16 := by decide +kernel

private theorem box5375_13_gram15_run : box5375_13_gram14_left.bind (run row5375Orientation.signs 23 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96baa4b9a6b865b864b8b7a8b5a8b4a8a3b7) = box5375_13_gram15_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96baa4b9a6b865b864b8b7a8b5a8b4a8a3b7 box5375_13_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96ba box5375_13_gram15_run8_eq (box5375_13_gram15_run16_eq))

def box5375_13_gram15 : Tree 12 := .close 23 0x654164b8b4a851b75187b1a681a6719691a4b184a164a154a17397ba96baa4b9a6b865b864b8b7a8b5a8b4a8a3b7
private theorem box5375_13_gram15_checked : box5375_13_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram15_run (by decide +kernel)

private def box5375_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram14_right.bind (run row5375Orientation.signs 8 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba96ba76ba95baa6b865b854b8b7a8b5a8))).map Grid.toRows)
private def box5375_13_gram16_run0 : Option (Grid 12) := box5375_13_gram16_run0Rows.map Grid.ofRows
private theorem box5375_13_gram16_run0_eq : (box5375_13_gram14_right.bind (run row5375Orientation.signs 8 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba96ba76ba95baa6b865b854b8b7a8b5a8)) = box5375_13_gram16_run0 := by decide +kernel

private def box5375_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram16_run0.bind (run row5375Orientation.signs 8 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba))).map Grid.toRows)
private def box5375_13_gram16_run8 : Option (Grid 12) := box5375_13_gram16_run8Rows.map Grid.ofRows
private theorem box5375_13_gram16_run8_eq : (box5375_13_gram16_run0.bind (run row5375Orientation.signs 8 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba)) = box5375_13_gram16_run8 := by decide +kernel

private def box5375_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram16_run8.bind (run row5375Orientation.signs 7 0x541040b851b75187b1a67196b075))).map Grid.toRows)
private def box5375_13_gram16_run16 : Option (Grid 12) := box5375_13_gram16_run16Rows.map Grid.ofRows
private theorem box5375_13_gram16_run16_eq : (box5375_13_gram16_run8.bind (run row5375Orientation.signs 7 0x541040b851b75187b1a67196b075)) = box5375_13_gram16_run16 := by decide +kernel

private theorem box5375_13_gram16_run : box5375_13_gram14_right.bind (run row5375Orientation.signs 23 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba96ba76ba95baa6b865b854b8b7a8b5a8) = box5375_13_gram16_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba96ba76ba95baa6b865b854b8b7a8b5a8 box5375_13_gram16_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba box5375_13_gram16_run8_eq (box5375_13_gram16_run16_eq))

def box5375_13_gram16 : Tree 12 := .close 23 0x541040b851b75187b1a67196b0758075b184b154915481545162506297ba96ba76ba95baa6b865b854b8b7a8b5a8
private theorem box5375_13_gram16_checked : box5375_13_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram16_run (by decide +kernel)

def box5375_13_gram14 : Tree 12 := .split 10 0x81a6a1737163b062806276a8b2868265a6b865b8 10 11 (-84004686223134) box5375_13_gram15 box5375_13_gram16
private theorem box5375_13_gram14_checked : box5375_13_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram14_run box5375_13_gram14_left_eq box5375_13_gram14_right_eq box5375_13_gram15_checked box5375_13_gram16_checked

def box5375_13_gram12 : Tree 12 := .split 14 0x807383a774b5a685a153516265b8b5a896b7a3b783b7b5a7b7a8b4a8 6 8 (-95661427252296) box5375_13_gram13 box5375_13_gram14
private theorem box5375_13_gram12_checked : box5375_13_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_13_gram12_run box5375_13_gram12_left_eq box5375_13_gram12_right_eq box5375_13_gram13_checked box5375_13_gram14_checked

private def box5375_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7))).map Grid.toRows)
private def box5375_13_gram17_run0 : Option (Grid 12) := box5375_13_gram17_run0Rows.map Grid.ofRows
private theorem box5375_13_gram17_run0_eq : (box5375_13_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7)) = box5375_13_gram17_run0 := by decide +kernel

private def box5375_13_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram17_run0.bind (run row5375Orientation.signs 6 0x4031437074504350431054b8))).map Grid.toRows)
private def box5375_13_gram17_run8 : Option (Grid 12) := box5375_13_gram17_run8Rows.map Grid.ofRows
private theorem box5375_13_gram17_run8_eq : (box5375_13_gram17_run0.bind (run row5375Orientation.signs 6 0x4031437074504350431054b8)) = box5375_13_gram17_run8 := by decide +kernel

private theorem box5375_13_gram17_run : box5375_13_gram11_right.bind (run row5375Orientation.signs 14 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7) = box5375_13_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7 box5375_13_gram17_run0_eq (box5375_13_gram17_run8_eq)

def box5375_13_gram17 : Tree 12 := .close 14 0x4031437074504350431054b8b49540755062605265b854b8b5a8b5a7
private theorem box5375_13_gram17_checked : box5375_13_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram17_run (by decide +kernel)

def box5375_13_gram11 : Tree 12 := .split 0 0x0 10 11 (-65230554849532) box5375_13_gram12 box5375_13_gram17
private theorem box5375_13_gram11_checked : box5375_13_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_13_gram11_run box5375_13_gram11_left_eq box5375_13_gram11_right_eq box5375_13_gram12_checked box5375_13_gram17_checked

private theorem box5375_13_gram18_run : box5375_13_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_13_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_13_gram10_right

private def box5375_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram10_right 0 0 10 11 (-65230554849532) false).map Grid.toRows)
private def box5375_13_gram18_left : Option (Grid 12) := box5375_13_gram18_leftRows.map Grid.ofRows
private theorem box5375_13_gram18_left_eq : splitChild? row5375Orientation.signs box5375_13_gram10_right 0 0 10 11 (-65230554849532) false = box5375_13_gram18_left := by decide +kernel

private def box5375_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram10_right 0 0 10 11 (-65230554849532) true).map Grid.toRows)
private def box5375_13_gram18_right : Option (Grid 12) := box5375_13_gram18_rightRows.map Grid.ofRows
private theorem box5375_13_gram18_right_eq : splitChild? row5375Orientation.signs box5375_13_gram10_right 0 0 10 11 (-65230554849532) true = box5375_13_gram18_right := by decide +kernel

private def box5375_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram18_left.bind (run row5375Orientation.signs 8 0x7163b5a8b5a783a5a4b9b7a8b4a8a3b7))).map Grid.toRows)
private def box5375_13_gram19_run0 : Option (Grid 12) := box5375_13_gram19_run0Rows.map Grid.ofRows
private theorem box5375_13_gram19_run0_eq : (box5375_13_gram18_left.bind (run row5375Orientation.signs 8 0x7163b5a8b5a783a5a4b9b7a8b4a8a3b7)) = box5375_13_gram19_run0 := by decide +kernel

private theorem box5375_13_gram19_run : box5375_13_gram18_left.bind (run row5375Orientation.signs 8 0x7163b5a8b5a783a5a4b9b7a8b4a8a3b7) = box5375_13_gram19_run0 :=
  box5375_13_gram19_run0_eq

private def box5375_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram19_run0 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box5375_13_gram19_left : Option (Grid 12) := box5375_13_gram19_leftRows.map Grid.ofRows
private theorem box5375_13_gram19_left_eq : splitChild? row5375Orientation.signs box5375_13_gram19_run0 0 0 6 8 (-50342003818984) false = box5375_13_gram19_left := by decide +kernel

private def box5375_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram19_run0 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box5375_13_gram19_right : Option (Grid 12) := box5375_13_gram19_rightRows.map Grid.ofRows
private theorem box5375_13_gram19_right_eq : splitChild? row5375Orientation.signs box5375_13_gram19_run0 0 0 6 8 (-50342003818984) true = box5375_13_gram19_right := by decide +kernel

private def box5375_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram19_left.bind (run row5375Orientation.signs 6 0x716376b3b062b286a6858261))).map Grid.toRows)
private def box5375_13_gram20_run0 : Option (Grid 12) := box5375_13_gram20_run0Rows.map Grid.ofRows
private theorem box5375_13_gram20_run0_eq : (box5375_13_gram19_left.bind (run row5375Orientation.signs 6 0x716376b3b062b286a6858261)) = box5375_13_gram20_run0 := by decide +kernel

private theorem box5375_13_gram20_run : box5375_13_gram19_left.bind (run row5375Orientation.signs 6 0x716376b3b062b286a6858261) = box5375_13_gram20_run0 :=
  box5375_13_gram20_run0_eq

private def box5375_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram20_run0 0 0 10 11 (-84004686223134) false).map Grid.toRows)
private def box5375_13_gram20_left : Option (Grid 12) := box5375_13_gram20_leftRows.map Grid.ofRows
private theorem box5375_13_gram20_left_eq : splitChild? row5375Orientation.signs box5375_13_gram20_run0 0 0 10 11 (-84004686223134) false = box5375_13_gram20_left := by decide +kernel

private def box5375_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram20_run0 0 0 10 11 (-84004686223134) true).map Grid.toRows)
private def box5375_13_gram20_right : Option (Grid 12) := box5375_13_gram20_rightRows.map Grid.ofRows
private theorem box5375_13_gram20_right_eq : splitChild? row5375Orientation.signs box5375_13_gram20_run0 0 0 10 11 (-84004686223134) true = box5375_13_gram20_right := by decide +kernel

private def box5375_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram20_left.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265b07297baa4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_13_gram21_run0 : Option (Grid 12) := box5375_13_gram21_run0Rows.map Grid.ofRows
private theorem box5375_13_gram21_run0_eq : (box5375_13_gram20_left.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265b07297baa4b9a6b865b8b7a8b5a8b4a8)) = box5375_13_gram21_run0 := by decide +kernel

private def box5375_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram21_run0.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265))).map Grid.toRows)
private def box5375_13_gram21_run8 : Option (Grid 12) := box5375_13_gram21_run8Rows.map Grid.ofRows
private theorem box5375_13_gram21_run8_eq : (box5375_13_gram21_run0.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265)) = box5375_13_gram21_run8 := by decide +kernel

private def box5375_13_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram21_run8.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a8))).map Grid.toRows)
private def box5375_13_gram21_run16 : Option (Grid 12) := box5375_13_gram21_run16Rows.map Grid.ofRows
private theorem box5375_13_gram21_run16_eq : (box5375_13_gram21_run8.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a8)) = box5375_13_gram21_run16 := by decide +kernel

private def box5375_13_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram21_run16.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162))).map Grid.toRows)
private def box5375_13_gram21_run24 : Option (Grid 12) := box5375_13_gram21_run24Rows.map Grid.ofRows
private theorem box5375_13_gram21_run24_eq : (box5375_13_gram21_run16.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162)) = box5375_13_gram21_run24 := by decide +kernel

private def box5375_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram21_run24.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6))).map Grid.toRows)
private def box5375_13_gram21_run32 : Option (Grid 12) := box5375_13_gram21_run32Rows.map Grid.ofRows
private theorem box5375_13_gram21_run32_eq : (box5375_13_gram21_run24.bind (run row5375Orientation.signs 8 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6)) = box5375_13_gram21_run32 := by decide +kernel

private def box5375_13_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram21_run32.bind (run row5375Orientation.signs 4 0x964264a142a1a461))).map Grid.toRows)
private def box5375_13_gram21_run40 : Option (Grid 12) := box5375_13_gram21_run40Rows.map Grid.ofRows
private theorem box5375_13_gram21_run40_eq : (box5375_13_gram21_run32.bind (run row5375Orientation.signs 4 0x964264a142a1a461)) = box5375_13_gram21_run40 := by decide +kernel

private theorem box5375_13_gram21_run : box5375_13_gram20_left.bind (run row5375Orientation.signs 44 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265b07297baa4b9a6b865b8b7a8b5a8b4a8) = box5375_13_gram21_run40 :=
  run_from_eq row5375Orientation.signs 8 36 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265b07297baa4b9a6b865b8b7a8b5a8b4a8 box5375_13_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 28 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265 box5375_13_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 20 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a8 box5375_13_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 12 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162 box5375_13_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 4 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6 box5375_13_gram21_run32_eq (box5375_13_gram21_run40_eq)))))

def box5375_13_gram21 : Tree 12 := .close 44 0x964264a142a1a461a261a6414210a4b964b8b4a892b792b6a1b6a186b1848174a154a17351638162425165415120a4b964b8b4a874a864a854a896b7a3b750b7b37674a576858265b07297baa4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_13_gram21_checked : box5375_13_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram21_run (by decide +kernel)

private def box5375_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8))).map Grid.toRows)
private def box5375_13_gram22_run0 : Option (Grid 12) := box5375_13_gram22_run0Rows.map Grid.ofRows
private theorem box5375_13_gram22_run0_eq : (box5375_13_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8)) = box5375_13_gram22_run0 := by decide +kernel

private def box5375_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram22_run0.bind (run row5375Orientation.signs 4 0x9186819491848162))).map Grid.toRows)
private def box5375_13_gram22_run8 : Option (Grid 12) := box5375_13_gram22_run8Rows.map Grid.ofRows
private theorem box5375_13_gram22_run8_eq : (box5375_13_gram22_run0.bind (run row5375Orientation.signs 4 0x9186819491848162)) = box5375_13_gram22_run8 := by decide +kernel

private theorem box5375_13_gram22_run : box5375_13_gram20_right.bind (run row5375Orientation.signs 12 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8) = box5375_13_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8 box5375_13_gram22_run0_eq (box5375_13_gram22_run8_eq)

def box5375_13_gram22 : Tree 12 := .close 12 0x918681949184816298ba82b5987597ba96ba95baa6b8b5a8
private theorem box5375_13_gram22_checked : box5375_13_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram22_run (by decide +kernel)

def box5375_13_gram20 : Tree 12 := .split 6 0x716376b3b062b286a6858261 10 11 (-84004686223134) box5375_13_gram21 box5375_13_gram22
private theorem box5375_13_gram20_checked : box5375_13_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box5375_13_gram20_run box5375_13_gram20_left_eq box5375_13_gram20_right_eq box5375_13_gram21_checked box5375_13_gram22_checked

private def box5375_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram19_right.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685a385b36583658265a6b865b864b8a685))).map Grid.toRows)
private def box5375_13_gram23_run0 : Option (Grid 12) := box5375_13_gram23_run0Rows.map Grid.ofRows
private theorem box5375_13_gram23_run0_eq : (box5375_13_gram19_right.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685a385b36583658265a6b865b864b8a685)) = box5375_13_gram23_run0 := by decide +kernel

private def box5375_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_run0.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685))).map Grid.toRows)
private def box5375_13_gram23_run8 : Option (Grid 12) := box5375_13_gram23_run8Rows.map Grid.ofRows
private theorem box5375_13_gram23_run8_eq : (box5375_13_gram23_run0.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685)) = box5375_13_gram23_run8 := by decide +kernel

private def box5375_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_run8.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687))).map Grid.toRows)
private def box5375_13_gram23_run16 : Option (Grid 12) := box5375_13_gram23_run16Rows.map Grid.ofRows
private theorem box5375_13_gram23_run16_eq : (box5375_13_gram23_run8.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687)) = box5375_13_gram23_run16 := by decide +kernel

private def box5375_13_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_run16.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3))).map Grid.toRows)
private def box5375_13_gram23_run24 : Option (Grid 12) := box5375_13_gram23_run24Rows.map Grid.ofRows
private theorem box5375_13_gram23_run24_eq : (box5375_13_gram23_run16.bind (run row5375Orientation.signs 8 0x431042b84021a6874251b286518682a551a476b3)) = box5375_13_gram23_run24 := by decide +kernel

private def box5375_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_run24.bind (run row5375Orientation.signs 2 0x431042b8))).map Grid.toRows)
private def box5375_13_gram23_run32 : Option (Grid 12) := box5375_13_gram23_run32Rows.map Grid.ofRows
private theorem box5375_13_gram23_run32_eq : (box5375_13_gram23_run24.bind (run row5375Orientation.signs 2 0x431042b8)) = box5375_13_gram23_run32 := by decide +kernel

private theorem box5375_13_gram23_run : box5375_13_gram19_right.bind (run row5375Orientation.signs 34 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685a385b36583658265a6b865b864b8a685) = box5375_13_gram23_run32 :=
  run_from_eq row5375Orientation.signs 8 26 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685a385b36583658265a6b865b864b8a685 box5375_13_gram23_run0_eq (run_from_eq row5375Orientation.signs 8 18 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685 box5375_13_gram23_run8_eq (run_from_eq row5375Orientation.signs 8 10 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687 box5375_13_gram23_run16_eq (run_from_eq row5375Orientation.signs 8 2 0x431042b84021a6874251b286518682a551a476b3 box5375_13_gram23_run24_eq (box5375_13_gram23_run32_eq))))

private def box5375_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram23_run32 0 0 10 11 (-84004686223134) false).map Grid.toRows)
private def box5375_13_gram23_left : Option (Grid 12) := box5375_13_gram23_leftRows.map Grid.ofRows
private theorem box5375_13_gram23_left_eq : splitChild? row5375Orientation.signs box5375_13_gram23_run32 0 0 10 11 (-84004686223134) false = box5375_13_gram23_left := by decide +kernel

private def box5375_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram23_run32 0 0 10 11 (-84004686223134) true).map Grid.toRows)
private def box5375_13_gram23_right : Option (Grid 12) := box5375_13_gram23_rightRows.map Grid.ofRows
private theorem box5375_13_gram23_right_eq : splitChild? row5375Orientation.signs box5375_13_gram23_run32 0 0 10 11 (-84004686223134) true = box5375_13_gram23_right := by decide +kernel

private def box5375_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_left.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b854b8b7a876a8b5a8b4a864a8a3b7b3a6))).map Grid.toRows)
private def box5375_13_gram24_run0 : Option (Grid 12) := box5375_13_gram24_run0Rows.map Grid.ofRows
private theorem box5375_13_gram24_run0_eq : (box5375_13_gram23_left.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b854b8b7a876a8b5a8b4a864a8a3b7b3a6)) = box5375_13_gram24_run0 := by decide +kernel

private def box5375_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram24_run0.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b8))).map Grid.toRows)
private def box5375_13_gram24_run8 : Option (Grid 12) := box5375_13_gram24_run8Rows.map Grid.ofRows
private theorem box5375_13_gram24_run8_eq : (box5375_13_gram24_run0.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b8)) = box5375_13_gram24_run8 := by decide +kernel

private def box5375_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram24_run8.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a154))).map Grid.toRows)
private def box5375_13_gram24_run16 : Option (Grid 12) := box5375_13_gram24_run16Rows.map Grid.ofRows
private theorem box5375_13_gram24_run16_eq : (box5375_13_gram24_run8.bind (run row5375Orientation.signs 8 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a154)) = box5375_13_gram24_run16 := by decide +kernel

private def box5375_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram24_run16.bind (run row5375Orientation.signs 4 0x321032b721b7b3a6))).map Grid.toRows)
private def box5375_13_gram24_run24 : Option (Grid 12) := box5375_13_gram24_run24Rows.map Grid.ofRows
private theorem box5375_13_gram24_run24_eq : (box5375_13_gram24_run16.bind (run row5375Orientation.signs 4 0x321032b721b7b3a6)) = box5375_13_gram24_run24 := by decide +kernel

private theorem box5375_13_gram24_run : box5375_13_gram23_left.bind (run row5375Orientation.signs 28 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b854b8b7a876a8b5a8b4a864a8a3b7b3a6) = box5375_13_gram24_run24 :=
  run_from_eq row5375Orientation.signs 8 20 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b854b8b7a876a8b5a8b4a864a8a3b7b3a6 box5375_13_gram24_run0_eq (run_from_eq row5375Orientation.signs 8 12 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b8 box5375_13_gram24_run8_eq (run_from_eq row5375Orientation.signs 8 4 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a154 box5375_13_gram24_run16_eq (box5375_13_gram24_run24_eq)))

def box5375_13_gram24 : Tree 12 := .close 28 0x321032b721b7b3a6b1a6718681657165b1a4b1845164a15461546453546143baa4b9a6b865b864b854b8b7a876a8b5a8b4a864a8a3b7b3a6
private theorem box5375_13_gram24_checked : box5375_13_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram24_run (by decide +kernel)

private def box5375_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram23_right.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251213054b8b7a8b5a864a8a3b732b7b3a6))).map Grid.toRows)
private def box5375_13_gram25_run0 : Option (Grid 12) := box5375_13_gram25_run0Rows.map Grid.ofRows
private theorem box5375_13_gram25_run0_eq : (box5375_13_gram23_right.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251213054b8b7a8b5a864a8a3b732b7b3a6)) = box5375_13_gram25_run0 := by decide +kernel

private def box5375_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram25_run0.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251))).map Grid.toRows)
private def box5375_13_gram25_run8 : Option (Grid 12) := box5375_13_gram25_run8Rows.map Grid.ofRows
private theorem box5375_13_gram25_run8_eq : (box5375_13_gram25_run0.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251)) = box5375_13_gram25_run8 := by decide +kernel

private def box5375_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram25_run8.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b286))).map Grid.toRows)
private def box5375_13_gram25_run16 : Option (Grid 12) := box5375_13_gram25_run16Rows.map Grid.ofRows
private theorem box5375_13_gram25_run16_eq : (box5375_13_gram25_run8.bind (run row5375Orientation.signs 8 0x6541652154212130321042b864a832b7a687b3a6b286)) = box5375_13_gram25_run16 := by decide +kernel

private def box5375_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram25_run16.bind (run row5375Orientation.signs 3 0x654165215421))).map Grid.toRows)
private def box5375_13_gram25_run24 : Option (Grid 12) := box5375_13_gram25_run24Rows.map Grid.ofRows
private theorem box5375_13_gram25_run24_eq : (box5375_13_gram25_run16.bind (run row5375Orientation.signs 3 0x654165215421)) = box5375_13_gram25_run24 := by decide +kernel

private theorem box5375_13_gram25_run : box5375_13_gram23_right.bind (run row5375Orientation.signs 27 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251213054b8b7a8b5a864a8a3b732b7b3a6) = box5375_13_gram25_run24 :=
  run_from_eq row5375Orientation.signs 8 19 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251213054b8b7a8b5a864a8a3b732b7b3a6 box5375_13_gram25_run0_eq (run_from_eq row5375Orientation.signs 8 11 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251 box5375_13_gram25_run8_eq (run_from_eq row5375Orientation.signs 8 3 0x6541652154212130321042b864a832b7a687b3a6b286 box5375_13_gram25_run16_eq (box5375_13_gram25_run24_eq)))

def box5375_13_gram25 : Tree 12 := .close 27 0x6541652154212130321042b864a832b7a687b3a6b28682b582a55164a254615476b364524251213054b8b7a8b5a864a8a3b732b7b3a6
private theorem box5375_13_gram25_checked : box5375_13_gram25.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram25_run (by decide +kernel)

def box5375_13_gram23 : Tree 12 := .split 34 0x431042b84021a6874251b286518682a551a476b3a2b6a186b376a17676b3716376a8a687b286b37676b3a1738162a38764b57685a385b36583658265a6b865b864b8a685 10 11 (-84004686223134) box5375_13_gram24 box5375_13_gram25
private theorem box5375_13_gram23_checked : box5375_13_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram23_run box5375_13_gram23_left_eq box5375_13_gram23_right_eq box5375_13_gram24_checked box5375_13_gram25_checked

def box5375_13_gram19 : Tree 12 := .split 8 0x7163b5a8b5a783a5a4b9b7a8b4a8a3b7 6 8 (-50342003818984) box5375_13_gram20 box5375_13_gram23
private theorem box5375_13_gram19_checked : box5375_13_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box5375_13_gram19_run box5375_13_gram19_left_eq box5375_13_gram19_right_eq box5375_13_gram20_checked box5375_13_gram23_checked

private def box5375_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram18_right.bind (run row5375Orientation.signs 8 0xa0858162806282b5b49595bab7a8b5a8b5a7))).map Grid.toRows)
private def box5375_13_gram26_run0 : Option (Grid 12) := box5375_13_gram26_run0Rows.map Grid.ofRows
private theorem box5375_13_gram26_run0_eq : (box5375_13_gram18_right.bind (run row5375Orientation.signs 8 0xa0858162806282b5b49595bab7a8b5a8b5a7)) = box5375_13_gram26_run0 := by decide +kernel

private def box5375_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram26_run0.bind (run row5375Orientation.signs 1 0xa085))).map Grid.toRows)
private def box5375_13_gram26_run8 : Option (Grid 12) := box5375_13_gram26_run8Rows.map Grid.ofRows
private theorem box5375_13_gram26_run8_eq : (box5375_13_gram26_run0.bind (run row5375Orientation.signs 1 0xa085)) = box5375_13_gram26_run8 := by decide +kernel

private theorem box5375_13_gram26_run : box5375_13_gram18_right.bind (run row5375Orientation.signs 9 0xa0858162806282b5b49595bab7a8b5a8b5a7) = box5375_13_gram26_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0xa0858162806282b5b49595bab7a8b5a8b5a7 box5375_13_gram26_run0_eq (box5375_13_gram26_run8_eq)

private def box5375_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram26_run8 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box5375_13_gram26_left : Option (Grid 12) := box5375_13_gram26_leftRows.map Grid.ofRows
private theorem box5375_13_gram26_left_eq : splitChild? row5375Orientation.signs box5375_13_gram26_run8 0 0 6 8 (-50342003818984) false = box5375_13_gram26_left := by decide +kernel

private def box5375_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram26_run8 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box5375_13_gram26_right : Option (Grid 12) := box5375_13_gram26_rightRows.map Grid.ofRows
private theorem box5375_13_gram26_right_eq : splitChild? row5375Orientation.signs box5375_13_gram26_run8 0 0 6 8 (-50342003818984) true = box5375_13_gram26_right := by decide +kernel

private def box5375_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram26_left.bind (run row5375Orientation.signs 8 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a08580755162b062506265b8b286b18481628261))).map Grid.toRows)
private def box5375_13_gram27_run0 : Option (Grid 12) := box5375_13_gram27_run0Rows.map Grid.ofRows
private theorem box5375_13_gram27_run0_eq : (box5375_13_gram26_left.bind (run row5375Orientation.signs 8 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a08580755162b062506265b8b286b18481628261)) = box5375_13_gram27_run0 := by decide +kernel

private def box5375_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram27_run0.bind (run row5375Orientation.signs 8 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a0858075))).map Grid.toRows)
private def box5375_13_gram27_run8 : Option (Grid 12) := box5375_13_gram27_run8Rows.map Grid.ofRows
private theorem box5375_13_gram27_run8_eq : (box5375_13_gram27_run0.bind (run row5375Orientation.signs 8 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a0858075)) = box5375_13_gram27_run8 := by decide +kernel

private def box5375_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram27_run8.bind (run row5375Orientation.signs 6 0x51a9a1b6b1a6a186a1549154))).map Grid.toRows)
private def box5375_13_gram27_run16 : Option (Grid 12) := box5375_13_gram27_run16Rows.map Grid.ofRows
private theorem box5375_13_gram27_run16_eq : (box5375_13_gram27_run8.bind (run row5375Orientation.signs 6 0x51a9a1b6b1a6a186a1549154)) = box5375_13_gram27_run16 := by decide +kernel

private theorem box5375_13_gram27_run : box5375_13_gram26_left.bind (run row5375Orientation.signs 22 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a08580755162b062506265b8b286b18481628261) = box5375_13_gram27_run16 :=
  run_from_eq row5375Orientation.signs 8 14 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a08580755162b062506265b8b286b18481628261 box5375_13_gram27_run0_eq (run_from_eq row5375Orientation.signs 8 6 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a0858075 box5375_13_gram27_run8_eq (box5375_13_gram27_run16_eq))

def box5375_13_gram27 : Tree 12 := .close 22 0x51a9a1b6b1a6a186a1549154a682a120a6b8a0b7a685a285a08580755162b062506265b8b286b18481628261
private theorem box5375_13_gram27_checked : box5375_13_gram27.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram27_run (by decide +kernel)

private def box5375_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram26_right.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b072b162b062a6b876b8b286b186a6858261))).map Grid.toRows)
private def box5375_13_gram28_run0 : Option (Grid 12) := box5375_13_gram28_run0Rows.map Grid.ofRows
private theorem box5375_13_gram28_run0_eq : (box5375_13_gram26_right.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b072b162b062a6b876b8b286b186a6858261)) = box5375_13_gram28_run0 := by decide +kernel

private def box5375_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram28_run0.bind (run row5375Orientation.signs 5 0x716376b3b37676b3b072))).map Grid.toRows)
private def box5375_13_gram28_run8 : Option (Grid 12) := box5375_13_gram28_run8Rows.map Grid.ofRows
private theorem box5375_13_gram28_run8_eq : (box5375_13_gram28_run0.bind (run row5375Orientation.signs 5 0x716376b3b37676b3b072)) = box5375_13_gram28_run8 := by decide +kernel

private theorem box5375_13_gram28_run : box5375_13_gram26_right.bind (run row5375Orientation.signs 13 0x716376b3b37676b3b072b162b062a6b876b8b286b186a6858261) = box5375_13_gram28_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x716376b3b37676b3b072b162b062a6b876b8b286b186a6858261 box5375_13_gram28_run0_eq (box5375_13_gram28_run8_eq)

private def box5375_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram28_run8 0 0 10 11 (-46456423475930) false).map Grid.toRows)
private def box5375_13_gram28_left : Option (Grid 12) := box5375_13_gram28_leftRows.map Grid.ofRows
private theorem box5375_13_gram28_left_eq : splitChild? row5375Orientation.signs box5375_13_gram28_run8 0 0 10 11 (-46456423475930) false = box5375_13_gram28_left := by decide +kernel

private def box5375_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_13_gram28_run8 0 0 10 11 (-46456423475930) true).map Grid.toRows)
private def box5375_13_gram28_right : Option (Grid 12) := box5375_13_gram28_rightRows.map Grid.ofRows
private theorem box5375_13_gram28_right_eq : splitChild? row5375Orientation.signs box5375_13_gram28_run8 0 0 10 11 (-46456423475930) true = box5375_13_gram28_right := by decide +kernel

private def box5375_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram28_left.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b59875a06397ba95baa6b8b7a8b5a8a3b7))).map Grid.toRows)
private def box5375_13_gram29_run0 : Option (Grid 12) := box5375_13_gram29_run0Rows.map Grid.ofRows
private theorem box5375_13_gram29_run0_eq : (box5375_13_gram28_left.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b59875a06397ba95baa6b8b7a8b5a8a3b7)) = box5375_13_gram29_run0 := by decide +kernel

private def box5375_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram29_run0.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b5))).map Grid.toRows)
private def box5375_13_gram29_run8 : Option (Grid 12) := box5375_13_gram29_run8Rows.map Grid.ofRows
private theorem box5375_13_gram29_run8_eq : (box5375_13_gram29_run0.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b5)) = box5375_13_gram29_run8 := by decide +kernel

private def box5375_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram29_run8.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7))).map Grid.toRows)
private def box5375_13_gram29_run16 : Option (Grid 12) := box5375_13_gram29_run16Rows.map Grid.ofRows
private theorem box5375_13_gram29_run16_eq : (box5375_13_gram29_run8.bind (run row5375Orientation.signs 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7)) = box5375_13_gram29_run16 := by decide +kernel

private theorem box5375_13_gram29_run : box5375_13_gram28_left.bind (run row5375Orientation.signs 24 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b59875a06397ba95baa6b8b7a8b5a8a3b7) = box5375_13_gram29_run16 :=
  run_from_eq row5375Orientation.signs 8 16 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b59875a06397ba95baa6b8b7a8b5a8a3b7 box5375_13_gram29_run0_eq (run_from_eq row5375Orientation.signs 8 8 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b5 box5375_13_gram29_run8_eq (box5375_13_gram29_run16_eq))

def box5375_13_gram29 : Tree 12 := .close 24 0xb1a9a1b7a1b6b162b26171b9b1a9a1b7a186b18491848162a120a6b7a0b782b59875a06397ba95baa6b8b7a8b5a8a3b7
private theorem box5375_13_gram29_checked : box5375_13_gram29.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box5375_13_gram29_run (by decide +kernel)

private def box5375_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram28_right.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5b495a495a12095ba54b8b7a8b5a8a0b7))).map Grid.toRows)
private def box5375_13_gram30_run0 : Option (Grid 12) := box5375_13_gram30_run0Rows.map Grid.ofRows
private theorem box5375_13_gram30_run0_eq : (box5375_13_gram28_right.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5b495a495a12095ba54b8b7a8b5a8a0b7)) = box5375_13_gram30_run0 := by decide +kernel

private def box5375_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram30_run0.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5))).map Grid.toRows)
private def box5375_13_gram30_run8 : Option (Grid 12) := box5375_13_gram30_run8Rows.map Grid.ofRows
private theorem box5375_13_gram30_run8_eq : (box5375_13_gram30_run0.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5)) = box5375_13_gram30_run8 := by decide +kernel

private def box5375_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram30_run8.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4))).map Grid.toRows)
private def box5375_13_gram30_run16 : Option (Grid 12) := box5375_13_gram30_run16Rows.map Grid.ofRows
private theorem box5375_13_gram30_run16_eq : (box5375_13_gram30_run8.bind (run row5375Orientation.signs 8 0x54323261425143212130321021b6428551a4)) = box5375_13_gram30_run16 := by decide +kernel

private def box5375_13_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_13_gram30_run16.bind (run row5375Orientation.signs 1 0x5432))).map Grid.toRows)
private def box5375_13_gram30_run24 : Option (Grid 12) := box5375_13_gram30_run24Rows.map Grid.ofRows
private theorem box5375_13_gram30_run24_eq : (box5375_13_gram30_run16.bind (run row5375Orientation.signs 1 0x5432)) = box5375_13_gram30_run24 := by decide +kernel

private theorem box5375_13_gram30_run : box5375_13_gram28_right.bind (run row5375Orientation.signs 25 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5b495a495a12095ba54b8b7a8b5a8a0b7) = box5375_13_gram30_run24 :=
  run_from_eq row5375Orientation.signs 8 17 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5b495a495a12095ba54b8b7a8b5a8a0b7 box5375_13_gram30_run0_eq (run_from_eq row5375Orientation.signs 8 9 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5 box5375_13_gram30_run8_eq (run_from_eq row5375Orientation.signs 8 1 0x54323261425143212130321021b6428551a4 box5375_13_gram30_run16_eq (box5375_13_gram30_run24_eq)))

def box5375_13_gram30 : Tree 12 := .close 25 0x54323261425143212130321021b6428551a4b18451848162a4b842b8a1b7a18682b5b495a495a12095ba54b8b7a8b5a8a0b7
private theorem box5375_13_gram30_checked : box5375_13_gram30.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box5375_13_gram30_run (by decide +kernel)

def box5375_13_gram28 : Tree 12 := .split 13 0x716376b3b37676b3b072b162b062a6b876b8b286b186a6858261 10 11 (-46456423475930) box5375_13_gram29 box5375_13_gram30
private theorem box5375_13_gram28_checked : box5375_13_gram28.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram28_run box5375_13_gram28_left_eq box5375_13_gram28_right_eq box5375_13_gram29_checked box5375_13_gram30_checked

def box5375_13_gram26 : Tree 12 := .split 9 0xa0858162806282b5b49595bab7a8b5a8b5a7 6 8 (-50342003818984) box5375_13_gram27 box5375_13_gram28
private theorem box5375_13_gram26_checked : box5375_13_gram26.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram26_run box5375_13_gram26_left_eq box5375_13_gram26_right_eq box5375_13_gram27_checked box5375_13_gram28_checked

def box5375_13_gram18 : Tree 12 := .split 0 0x0 10 11 (-65230554849532) box5375_13_gram19 box5375_13_gram26
private theorem box5375_13_gram18_checked : box5375_13_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram18_run box5375_13_gram18_left_eq box5375_13_gram18_right_eq box5375_13_gram19_checked box5375_13_gram26_checked

def box5375_13_gram10 : Tree 12 := .split 0 0x0 6 8 (-73001715535640) box5375_13_gram11 box5375_13_gram18
private theorem box5375_13_gram10_checked : box5375_13_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram10_run box5375_13_gram10_left_eq box5375_13_gram10_right_eq box5375_13_gram11_checked box5375_13_gram18_checked

def box5375_13_gram8 : Tree 12 := .split 18 0x603221303210326121303210326121303210326121303210326121303210326121303210 10 11 (-102778817596736) box5375_13_gram9 box5375_13_gram10
private theorem box5375_13_gram8_checked : box5375_13_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_13_gram8_run box5375_13_gram8_left_eq box5375_13_gram8_right_eq box5375_13_gram9_checked box5375_13_gram10_checked

def box5375_13_gram0 : Tree 12 := .split 11 0xb37676b3b4a874a8b073516365723261403121305120 6 8 (-118321138968951) box5375_13_gram1 box5375_13_gram8
private theorem box5375_13_gram0_checked : box5375_13_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_13_start = true :=
  Tree.checkToFrom_split_eq box5375_13_gram0_run box5375_13_gram0_left_eq box5375_13_gram0_right_eq box5375_13_gram1_checked box5375_13_gram8_checked

def box5375_13 : CoherenceTree 12 := .box box5375_13_gram0

theorem box5375_13_checked : box5375_13.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5375_13_gram0)
    box5375_13_start_eq box5375_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
