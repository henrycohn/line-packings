module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5375_11_start : Option (Grid 12) := box5375_11_startRows.map Grid.ofRows
private theorem box5375_11_start_eq : (some (angleStart row5375Pattern row5375Cuts (207851678114774, 208221114021707))) = box5375_11_start := by decide +kernel

private def box5375_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_start.bind (run row5375Orientation.signs 8 0x2130716374a8ba8776b3b0735163657232614031213051203210))).map Grid.toRows)
private def box5375_11_gram0_run0 : Option (Grid 12) := box5375_11_gram0_run0Rows.map Grid.ofRows
private theorem box5375_11_gram0_run0_eq : (box5375_11_start.bind (run row5375Orientation.signs 8 0x2130716374a8ba8776b3b0735163657232614031213051203210)) = box5375_11_gram0_run0 := by decide +kernel

private def box5375_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram0_run0.bind (run row5375Orientation.signs 5 0x2130716374a8ba8776b3))).map Grid.toRows)
private def box5375_11_gram0_run8 : Option (Grid 12) := box5375_11_gram0_run8Rows.map Grid.ofRows
private theorem box5375_11_gram0_run8_eq : (box5375_11_gram0_run0.bind (run row5375Orientation.signs 5 0x2130716374a8ba8776b3)) = box5375_11_gram0_run8 := by decide +kernel

private theorem box5375_11_gram0_run : box5375_11_start.bind (run row5375Orientation.signs 13 0x2130716374a8ba8776b3b0735163657232614031213051203210) = box5375_11_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x2130716374a8ba8776b3b0735163657232614031213051203210 box5375_11_gram0_run0_eq (box5375_11_gram0_run8_eq)

private def box5375_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram0_run8 0 0 6 8 (-116858542213403) false).map Grid.toRows)
private def box5375_11_gram0_left : Option (Grid 12) := box5375_11_gram0_leftRows.map Grid.ofRows
private theorem box5375_11_gram0_left_eq : splitChild? row5375Orientation.signs box5375_11_gram0_run8 0 0 6 8 (-116858542213403) false = box5375_11_gram0_left := by decide +kernel

private def box5375_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram0_run8 0 0 6 8 (-116858542213403) true).map Grid.toRows)
private def box5375_11_gram0_right : Option (Grid 12) := box5375_11_gram0_rightRows.map Grid.ofRows
private theorem box5375_11_gram0_right_eq : splitChild? row5375Orientation.signs box5375_11_gram0_run8 0 0 6 8 (-116858542213403) true = box5375_11_gram0_right := by decide +kernel

private def box5375_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram0_left.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210a687326121303210))).map Grid.toRows)
private def box5375_11_gram1_run0 : Option (Grid 12) := box5375_11_gram1_run0Rows.map Grid.ofRows
private theorem box5375_11_gram1_run0_eq : (box5375_11_gram0_left.bind (run row5375Orientation.signs 8 0x603221303210326121303210326121303210326121303210326121303210a687326121303210)) = box5375_11_gram1_run0 := by decide +kernel

private def box5375_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130))).map Grid.toRows)
private def box5375_11_gram1_run8 : Option (Grid 12) := box5375_11_gram1_run8Rows.map Grid.ofRows
private theorem box5375_11_gram1_run8_eq : (box5375_11_gram1_run0.bind (run row5375Orientation.signs 8 0x60322130321032612130321032612130321032612130)) = box5375_11_gram1_run8 := by decide +kernel

private def box5375_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram1_run8.bind (run row5375Orientation.signs 3 0x603221303210))).map Grid.toRows)
private def box5375_11_gram1_run16 : Option (Grid 12) := box5375_11_gram1_run16Rows.map Grid.ofRows
private theorem box5375_11_gram1_run16_eq : (box5375_11_gram1_run8.bind (run row5375Orientation.signs 3 0x603221303210)) = box5375_11_gram1_run16 := by decide +kernel

private theorem box5375_11_gram1_run : box5375_11_gram0_left.bind (run row5375Orientation.signs 19 0x603221303210326121303210326121303210326121303210326121303210a687326121303210) = box5375_11_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 11 0x603221303210326121303210326121303210326121303210326121303210a687326121303210 box5375_11_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 3 0x60322130321032612130321032612130321032612130 box5375_11_gram1_run8_eq (box5375_11_gram1_run16_eq))

private def box5375_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram1_run16 0 0 10 11 (-103170303789979) false).map Grid.toRows)
private def box5375_11_gram1_left : Option (Grid 12) := box5375_11_gram1_leftRows.map Grid.ofRows
private theorem box5375_11_gram1_left_eq : splitChild? row5375Orientation.signs box5375_11_gram1_run16 0 0 10 11 (-103170303789979) false = box5375_11_gram1_left := by decide +kernel

private def box5375_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram1_run16 0 0 10 11 (-103170303789979) true).map Grid.toRows)
private def box5375_11_gram1_right : Option (Grid 12) := box5375_11_gram1_rightRows.map Grid.ofRows
private theorem box5375_11_gram1_right_eq : splitChild? row5375Orientation.signs box5375_11_gram1_run16 0 0 10 11 (-103170303789979) true = box5375_11_gram1_right := by decide +kernel

private def box5375_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram1_left.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_11_gram2_run0 : Option (Grid 12) := box5375_11_gram2_run0Rows.map Grid.ofRows
private theorem box5375_11_gram2_run0_eq : (box5375_11_gram1_left.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8)) = box5375_11_gram2_run0 := by decide +kernel

private def box5375_11_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram2_run0.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a8))).map Grid.toRows)
private def box5375_11_gram2_run8 : Option (Grid 12) := box5375_11_gram2_run8Rows.map Grid.ofRows
private theorem box5375_11_gram2_run8_eq : (box5375_11_gram2_run0.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a8)) = box5375_11_gram2_run8 := by decide +kernel

private def box5375_11_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram2_run8.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7))).map Grid.toRows)
private def box5375_11_gram2_run16 : Option (Grid 12) := box5375_11_gram2_run16Rows.map Grid.ofRows
private theorem box5375_11_gram2_run16_eq : (box5375_11_gram2_run8.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7)) = box5375_11_gram2_run16 := by decide +kernel

private def box5375_11_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram2_run16.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a254))).map Grid.toRows)
private def box5375_11_gram2_run24 : Option (Grid 12) := box5375_11_gram2_run24Rows.map Grid.ofRows
private theorem box5375_11_gram2_run24_eq : (box5375_11_gram2_run16.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a254)) = box5375_11_gram2_run24 := by decide +kernel

private def box5375_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram2_run24.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b154815451626542))).map Grid.toRows)
private def box5375_11_gram2_run32 : Option (Grid 12) := box5375_11_gram2_run32Rows.map Grid.ofRows
private theorem box5375_11_gram2_run32_eq : (box5375_11_gram2_run24.bind (run row5375Orientation.signs 8 0x518781b651b671b5b165b184b154815451626542)) = box5375_11_gram2_run32 := by decide +kernel

private def box5375_11_gram2_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram2_run32.bind (run row5375Orientation.signs 2 0x518781b6))).map Grid.toRows)
private def box5375_11_gram2_run40 : Option (Grid 12) := box5375_11_gram2_run40Rows.map Grid.ofRows
private theorem box5375_11_gram2_run40_eq : (box5375_11_gram2_run32.bind (run row5375Orientation.signs 2 0x518781b6)) = box5375_11_gram2_run40 := by decide +kernel

private theorem box5375_11_gram2_run : box5375_11_gram1_left.bind (run row5375Orientation.signs 42 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8) = box5375_11_gram2_run40 :=
  run_from_eq row5375Orientation.signs 8 34 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8 box5375_11_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 26 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a8 box5375_11_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 18 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7 box5375_11_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 10 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a254 box5375_11_gram2_run24_eq (run_from_eq row5375Orientation.signs 8 2 0x518781b651b671b5b165b184b154815451626542 box5375_11_gram2_run32_eq (box5375_11_gram2_run40_eq)))))

def box5375_11_gram2 : Tree 12 := .close 42 0x518781b651b671b5b165b184b1548154516265424251654142a882a5427551848174a25451424251a4b964b874a854a886b765b7ba97427597a451848174a4b976b874a854a8ba8774a5a4b9b7a9b4a9b5a8b4a8
private theorem box5375_11_gram2_checked : box5375_11_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram2_run (by decide +kernel)

private theorem box5375_11_gram3_run : box5375_11_gram1_right.bind (run row5375Orientation.signs 0 0x0) = box5375_11_gram1_right :=
  run_from_zero row5375Orientation.signs 0 box5375_11_gram1_right

private def box5375_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram1_right 0 0 6 8 (-162539828117555) false).map Grid.toRows)
private def box5375_11_gram3_left : Option (Grid 12) := box5375_11_gram3_leftRows.map Grid.ofRows
private theorem box5375_11_gram3_left_eq : splitChild? row5375Orientation.signs box5375_11_gram1_right 0 0 6 8 (-162539828117555) false = box5375_11_gram3_left := by decide +kernel

private def box5375_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram1_right 0 0 6 8 (-162539828117555) true).map Grid.toRows)
private def box5375_11_gram3_right : Option (Grid 12) := box5375_11_gram3_rightRows.map Grid.ofRows
private theorem box5375_11_gram3_right_eq : splitChild? row5375Orientation.signs box5375_11_gram1_right 0 0 6 8 (-162539828117555) true = box5375_11_gram3_right := by decide +kernel

private def box5375_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_11_gram4_run0 : Option (Grid 12) := box5375_11_gram4_run0Rows.map Grid.ofRows
private theorem box5375_11_gram4_run0_eq : (box5375_11_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_11_gram4_run0 := by decide +kernel

private theorem box5375_11_gram4_run : box5375_11_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_11_gram4_run0 :=
  box5375_11_gram4_run0_eq

def box5375_11_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_11_gram4_checked : box5375_11_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram4_run (by decide +kernel)

private theorem box5375_11_gram5_run : box5375_11_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_11_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_11_gram3_right

private def box5375_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram3_right 0 0 10 11 (-64333137097539) false).map Grid.toRows)
private def box5375_11_gram5_left : Option (Grid 12) := box5375_11_gram5_leftRows.map Grid.ofRows
private theorem box5375_11_gram5_left_eq : splitChild? row5375Orientation.signs box5375_11_gram3_right 0 0 10 11 (-64333137097539) false = box5375_11_gram5_left := by decide +kernel

private def box5375_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram3_right 0 0 10 11 (-64333137097539) true).map Grid.toRows)
private def box5375_11_gram5_right : Option (Grid 12) := box5375_11_gram5_rightRows.map Grid.ofRows
private theorem box5375_11_gram5_right_eq : splitChild? row5375Orientation.signs box5375_11_gram3_right 0 0 10 11 (-64333137097539) true = box5375_11_gram5_right := by decide +kernel

private def box5375_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_11_gram6_run0 : Option (Grid 12) := box5375_11_gram6_run0Rows.map Grid.ofRows
private theorem box5375_11_gram6_run0_eq : (box5375_11_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a765a776b8b7a8)) = box5375_11_gram6_run0 := by decide +kernel

private def box5375_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram6_run0.bind (run row5375Orientation.signs 2 0xb075b063))).map Grid.toRows)
private def box5375_11_gram6_run8 : Option (Grid 12) := box5375_11_gram6_run8Rows.map Grid.ofRows
private theorem box5375_11_gram6_run8_eq : (box5375_11_gram6_run0.bind (run row5375Orientation.signs 2 0xb075b063)) = box5375_11_gram6_run8 := by decide +kernel

private theorem box5375_11_gram6_run : box5375_11_gram5_left.bind (run row5375Orientation.signs 10 0xb075b0635062605265b8b5a8b5a765a776b8b7a8) = box5375_11_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xb075b0635062605265b8b5a8b5a765a776b8b7a8 box5375_11_gram6_run0_eq (box5375_11_gram6_run8_eq)

def box5375_11_gram6 : Tree 12 := .close 10 0xb075b0635062605265b8b5a8b5a765a776b8b7a8
private theorem box5375_11_gram6_checked : box5375_11_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram6_run (by decide +kernel)

private def box5375_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7))).map Grid.toRows)
private def box5375_11_gram7_run0 : Option (Grid 12) := box5375_11_gram7_run0Rows.map Grid.ofRows
private theorem box5375_11_gram7_run0_eq : (box5375_11_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7)) = box5375_11_gram7_run0 := by decide +kernel

private theorem box5375_11_gram7_run : box5375_11_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7) = box5375_11_gram7_run0 :=
  box5375_11_gram7_run0_eq

def box5375_11_gram7 : Tree 12 := .close 5 0x65a9a6b865b8b5a8b5a7
private theorem box5375_11_gram7_checked : box5375_11_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram7_run (by decide +kernel)

def box5375_11_gram5 : Tree 12 := .split 0 0x0 10 11 (-64333137097539) box5375_11_gram6 box5375_11_gram7
private theorem box5375_11_gram5_checked : box5375_11_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram5_run box5375_11_gram5_left_eq box5375_11_gram5_right_eq box5375_11_gram6_checked box5375_11_gram7_checked

def box5375_11_gram3 : Tree 12 := .split 0 0x0 6 8 (-162539828117555) box5375_11_gram4 box5375_11_gram5
private theorem box5375_11_gram3_checked : box5375_11_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram3_run box5375_11_gram3_left_eq box5375_11_gram3_right_eq box5375_11_gram4_checked box5375_11_gram5_checked

def box5375_11_gram1 : Tree 12 := .split 19 0x603221303210326121303210326121303210326121303210326121303210a687326121303210 10 11 (-103170303789979) box5375_11_gram2 box5375_11_gram3
private theorem box5375_11_gram1_checked : box5375_11_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_11_gram1_run box5375_11_gram1_left_eq box5375_11_gram1_right_eq box5375_11_gram2_checked box5375_11_gram3_checked

private def box5375_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram0_right.bind (run row5375Orientation.signs 8 0x60323210213032103261213032103261213032103261213032103261213032103261))).map Grid.toRows)
private def box5375_11_gram8_run0 : Option (Grid 12) := box5375_11_gram8_run0Rows.map Grid.ofRows
private theorem box5375_11_gram8_run0_eq : (box5375_11_gram0_right.bind (run row5375Orientation.signs 8 0x60323210213032103261213032103261213032103261213032103261213032103261)) = box5375_11_gram8_run0 := by decide +kernel

private def box5375_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram8_run0.bind (run row5375Orientation.signs 8 0x603232102130321032612130321032612130))).map Grid.toRows)
private def box5375_11_gram8_run8 : Option (Grid 12) := box5375_11_gram8_run8Rows.map Grid.ofRows
private theorem box5375_11_gram8_run8_eq : (box5375_11_gram8_run0.bind (run row5375Orientation.signs 8 0x603232102130321032612130321032612130)) = box5375_11_gram8_run8 := by decide +kernel

private def box5375_11_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram8_run8.bind (run row5375Orientation.signs 1 0x6032))).map Grid.toRows)
private def box5375_11_gram8_run16 : Option (Grid 12) := box5375_11_gram8_run16Rows.map Grid.ofRows
private theorem box5375_11_gram8_run16_eq : (box5375_11_gram8_run8.bind (run row5375Orientation.signs 1 0x6032)) = box5375_11_gram8_run16 := by decide +kernel

private theorem box5375_11_gram8_run : box5375_11_gram0_right.bind (run row5375Orientation.signs 17 0x60323210213032103261213032103261213032103261213032103261213032103261) = box5375_11_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x60323210213032103261213032103261213032103261213032103261213032103261 box5375_11_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x603232102130321032612130321032612130 box5375_11_gram8_run8_eq (box5375_11_gram8_run16_eq))

private def box5375_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram8_run16 0 0 10 11 (-103170303789979) false).map Grid.toRows)
private def box5375_11_gram8_left : Option (Grid 12) := box5375_11_gram8_leftRows.map Grid.ofRows
private theorem box5375_11_gram8_left_eq : splitChild? row5375Orientation.signs box5375_11_gram8_run16 0 0 10 11 (-103170303789979) false = box5375_11_gram8_left := by decide +kernel

private def box5375_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram8_run16 0 0 10 11 (-103170303789979) true).map Grid.toRows)
private def box5375_11_gram8_right : Option (Grid 12) := box5375_11_gram8_rightRows.map Grid.ofRows
private theorem box5375_11_gram8_right_eq : splitChild? row5375Orientation.signs box5375_11_gram8_run16 0 0 10 11 (-103170303789979) true = box5375_11_gram8_right := by decide +kernel

private def box5375_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram8_left.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_11_gram9_run0 : Option (Grid 12) := box5375_11_gram9_run0Rows.map Grid.ofRows
private theorem box5375_11_gram9_run0_eq : (box5375_11_gram8_left.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8)) = box5375_11_gram9_run0 := by decide +kernel

private def box5375_11_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram9_run0.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8))).map Grid.toRows)
private def box5375_11_gram9_run8 : Option (Grid 12) := box5375_11_gram9_run8Rows.map Grid.ofRows
private theorem box5375_11_gram9_run8_eq : (box5375_11_gram9_run0.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8)) = box5375_11_gram9_run8 := by decide +kernel

private def box5375_11_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram9_run8.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a8))).map Grid.toRows)
private def box5375_11_gram9_run16 : Option (Grid 12) := box5375_11_gram9_run16Rows.map Grid.ofRows
private theorem box5375_11_gram9_run16_eq : (box5375_11_gram9_run8.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a8)) = box5375_11_gram9_run16 := by decide +kernel

private def box5375_11_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram9_run16.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a285))).map Grid.toRows)
private def box5375_11_gram9_run24 : Option (Grid 12) := box5375_11_gram9_run24Rows.map Grid.ofRows
private theorem box5375_11_gram9_run24_eq : (box5375_11_gram9_run16.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a285)) = box5375_11_gram9_run24 := by decide +kernel

private def box5375_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram9_run24.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254))).map Grid.toRows)
private def box5375_11_gram9_run32 : Option (Grid 12) := box5375_11_gram9_run32Rows.map Grid.ofRows
private theorem box5375_11_gram9_run32_eq : (box5375_11_gram9_run24.bind (run row5375Orientation.signs 8 0xb5616521213051b732a751b6b1847184a354a254)) = box5375_11_gram9_run32 := by decide +kernel

private def box5375_11_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram9_run32.bind (run row5375Orientation.signs 2 0xb5616521))).map Grid.toRows)
private def box5375_11_gram9_run40 : Option (Grid 12) := box5375_11_gram9_run40Rows.map Grid.ofRows
private theorem box5375_11_gram9_run40_eq : (box5375_11_gram9_run32.bind (run row5375Orientation.signs 2 0xb5616521)) = box5375_11_gram9_run40 := by decide +kernel

private theorem box5375_11_gram9_run : box5375_11_gram8_left.bind (run row5375Orientation.signs 42 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8) = box5375_11_gram9_run40 :=
  run_from_eq row5375Orientation.signs 8 34 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8 box5375_11_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 26 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8 box5375_11_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 18 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a8 box5375_11_gram9_run16_eq (run_from_eq row5375Orientation.signs 8 10 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a285 box5375_11_gram9_run24_eq (run_from_eq row5375Orientation.signs 8 2 0xb5616521213051b732a751b6b1847184a354a254 box5375_11_gram9_run32_eq (box5375_11_gram9_run40_eq)))))

def box5375_11_gram9 : Tree 12 := .close 42 0xb5616521213051b732a751b6b1847184a354a254b1548154514243514251431042a8a28551848174a254514282614251403174a854a8438742a551848174a4b974a854a8ba8774a5a4b9b7a9b4a965b8b5a8b4a8
private theorem box5375_11_gram9_checked : box5375_11_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram9_run (by decide +kernel)

private theorem box5375_11_gram10_run : box5375_11_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_11_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_11_gram8_right

private def box5375_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram8_right 0 0 6 8 (-71177256309251) false).map Grid.toRows)
private def box5375_11_gram10_left : Option (Grid 12) := box5375_11_gram10_leftRows.map Grid.ofRows
private theorem box5375_11_gram10_left_eq : splitChild? row5375Orientation.signs box5375_11_gram8_right 0 0 6 8 (-71177256309251) false = box5375_11_gram10_left := by decide +kernel

private def box5375_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram8_right 0 0 6 8 (-71177256309251) true).map Grid.toRows)
private def box5375_11_gram10_right : Option (Grid 12) := box5375_11_gram10_rightRows.map Grid.ofRows
private theorem box5375_11_gram10_right_eq : splitChild? row5375Orientation.signs box5375_11_gram8_right 0 0 6 8 (-71177256309251) true = box5375_11_gram10_right := by decide +kernel

private theorem box5375_11_gram11_run : box5375_11_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_11_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_11_gram10_left

private def box5375_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram10_left 0 0 10 11 (-64333137097539) false).map Grid.toRows)
private def box5375_11_gram11_left : Option (Grid 12) := box5375_11_gram11_leftRows.map Grid.ofRows
private theorem box5375_11_gram11_left_eq : splitChild? row5375Orientation.signs box5375_11_gram10_left 0 0 10 11 (-64333137097539) false = box5375_11_gram11_left := by decide +kernel

private def box5375_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram10_left 0 0 10 11 (-64333137097539) true).map Grid.toRows)
private def box5375_11_gram11_right : Option (Grid 12) := box5375_11_gram11_rightRows.map Grid.ofRows
private theorem box5375_11_gram11_right_eq : splitChild? row5375Orientation.signs box5375_11_gram10_left 0 0 10 11 (-64333137097539) true = box5375_11_gram11_right := by decide +kernel

private def box5375_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram11_left.bind (run row5375Orientation.signs 8 0xb376a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_11_gram12_run0 : Option (Grid 12) := box5375_11_gram12_run0Rows.map Grid.ofRows
private theorem box5375_11_gram12_run0_eq : (box5375_11_gram11_left.bind (run row5375Orientation.signs 8 0xb376a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8)) = box5375_11_gram12_run0 := by decide +kernel

private def box5375_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram12_run0.bind (run row5375Orientation.signs 3 0xb376a685a154))).map Grid.toRows)
private def box5375_11_gram12_run8 : Option (Grid 12) := box5375_11_gram12_run8Rows.map Grid.ofRows
private theorem box5375_11_gram12_run8_eq : (box5375_11_gram12_run0.bind (run row5375Orientation.signs 3 0xb376a685a154)) = box5375_11_gram12_run8 := by decide +kernel

private theorem box5375_11_gram12_run : box5375_11_gram11_left.bind (run row5375Orientation.signs 11 0xb376a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8) = box5375_11_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0xb376a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8 box5375_11_gram12_run0_eq (box5375_11_gram12_run8_eq)

private def box5375_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram12_run8 0 0 6 8 (-94017899261327) false).map Grid.toRows)
private def box5375_11_gram12_left : Option (Grid 12) := box5375_11_gram12_leftRows.map Grid.ofRows
private theorem box5375_11_gram12_left_eq : splitChild? row5375Orientation.signs box5375_11_gram12_run8 0 0 6 8 (-94017899261327) false = box5375_11_gram12_left := by decide +kernel

private def box5375_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram12_run8 0 0 6 8 (-94017899261327) true).map Grid.toRows)
private def box5375_11_gram12_right : Option (Grid 12) := box5375_11_gram12_rightRows.map Grid.ofRows
private theorem box5375_11_gram12_right_eq : splitChild? row5375Orientation.signs box5375_11_gram12_run8 0 0 6 8 (-94017899261327) true = box5375_11_gram12_right := by decide +kernel

private def box5375_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram12_left.bind (run row5375Orientation.signs 8 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153516250626052a6b865b864b865a8a687))).map Grid.toRows)
private def box5375_11_gram13_run0 : Option (Grid 12) := box5375_11_gram13_run0Rows.map Grid.ofRows
private theorem box5375_11_gram13_run0_eq : (box5375_11_gram12_left.bind (run row5375Orientation.signs 8 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153516250626052a6b865b864b865a8a687)) = box5375_11_gram13_run0 := by decide +kernel

private def box5375_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram13_run0.bind (run row5375Orientation.signs 8 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153))).map Grid.toRows)
private def box5375_11_gram13_run8 : Option (Grid 12) := box5375_11_gram13_run8Rows.map Grid.ofRows
private theorem box5375_11_gram13_run8_eq : (box5375_11_gram13_run0.bind (run row5375Orientation.signs 8 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153)) = box5375_11_gram13_run8 := by decide +kernel

private def box5375_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram13_run8.bind (run row5375Orientation.signs 7 0x5320321021b750b7b1a6b28670b5))).map Grid.toRows)
private def box5375_11_gram13_run16 : Option (Grid 12) := box5375_11_gram13_run16Rows.map Grid.ofRows
private theorem box5375_11_gram13_run16_eq : (box5375_11_gram13_run8.bind (run row5375Orientation.signs 7 0x5320321021b750b7b1a6b28670b5)) = box5375_11_gram13_run16 := by decide +kernel

private theorem box5375_11_gram13_run : box5375_11_gram12_left.bind (run row5375Orientation.signs 23 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153516250626052a6b865b864b865a8a687) = box5375_11_gram13_run16 :=
  run_from_eq row5375Orientation.signs 8 15 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153516250626052a6b865b864b865a8a687 box5375_11_gram13_run0_eq (run_from_eq row5375Orientation.signs 8 7 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153 box5375_11_gram13_run8_eq (box5375_11_gram13_run16_eq))

def box5375_11_gram13 : Tree 12 := .close 23 0x5320321021b750b7b1a6b28670b5b0758265b184a1648154a173b0637153516250626052a6b865b864b865a8a687
private theorem box5375_11_gram13_checked : box5375_11_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram13_run (by decide +kernel)

private def box5375_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram12_right.bind (run row5375Orientation.signs 3 0x64a881a6a6b8))).map Grid.toRows)
private def box5375_11_gram14_run0 : Option (Grid 12) := box5375_11_gram14_run0Rows.map Grid.ofRows
private theorem box5375_11_gram14_run0_eq : (box5375_11_gram12_right.bind (run row5375Orientation.signs 3 0x64a881a6a6b8)) = box5375_11_gram14_run0 := by decide +kernel

private theorem box5375_11_gram14_run : box5375_11_gram12_right.bind (run row5375Orientation.signs 3 0x64a881a6a6b8) = box5375_11_gram14_run0 :=
  box5375_11_gram14_run0_eq

private def box5375_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram14_run0 0 0 10 11 (-83751720443759) false).map Grid.toRows)
private def box5375_11_gram14_left : Option (Grid 12) := box5375_11_gram14_leftRows.map Grid.ofRows
private theorem box5375_11_gram14_left_eq : splitChild? row5375Orientation.signs box5375_11_gram14_run0 0 0 10 11 (-83751720443759) false = box5375_11_gram14_left := by decide +kernel

private def box5375_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram14_run0 0 0 10 11 (-83751720443759) true).map Grid.toRows)
private def box5375_11_gram14_right : Option (Grid 12) := box5375_11_gram14_rightRows.map Grid.ofRows
private theorem box5375_11_gram14_right_eq : splitChild? row5375Orientation.signs box5375_11_gram14_run0 0 0 10 11 (-83751720443759) true = box5375_11_gram14_right := by decide +kernel

private def box5375_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram14_left.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b865b864b854b8b7a876a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_11_gram15_run0 : Option (Grid 12) := box5375_11_gram15_run0Rows.map Grid.ofRows
private theorem box5375_11_gram15_run0_eq : (box5375_11_gram14_left.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b865b864b854b8b7a876a8b5a8b4a8a3b7)) = box5375_11_gram15_run0 := by decide +kernel

private def box5375_11_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram15_run0.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b8))).map Grid.toRows)
private def box5375_11_gram15_run8 : Option (Grid 12) := box5375_11_gram15_run8Rows.map Grid.ofRows
private theorem box5375_11_gram15_run8_eq : (box5375_11_gram15_run0.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b8)) = box5375_11_gram15_run8 := by decide +kernel

private def box5375_11_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram15_run8.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164))).map Grid.toRows)
private def box5375_11_gram15_run16 : Option (Grid 12) := box5375_11_gram15_run16Rows.map Grid.ofRows
private theorem box5375_11_gram15_run16_eq : (box5375_11_gram15_run8.bind (run row5375Orientation.signs 8 0x6541652164b8b4a851b75187b1a681a67196b184a164)) = box5375_11_gram15_run16 := by decide +kernel

private def box5375_11_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram15_run16.bind (run row5375Orientation.signs 3 0x6541652164b8))).map Grid.toRows)
private def box5375_11_gram15_run24 : Option (Grid 12) := box5375_11_gram15_run24Rows.map Grid.ofRows
private theorem box5375_11_gram15_run24_eq : (box5375_11_gram15_run16.bind (run row5375Orientation.signs 3 0x6541652164b8)) = box5375_11_gram15_run24 := by decide +kernel

private theorem box5375_11_gram15_run : box5375_11_gram14_left.bind (run row5375Orientation.signs 27 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b865b864b854b8b7a876a8b5a8b4a8a3b7) = box5375_11_gram15_run24 :=
  run_from_eq row5375Orientation.signs 8 19 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b865b864b854b8b7a876a8b5a8b4a8a3b7 box5375_11_gram15_run0_eq (run_from_eq row5375Orientation.signs 8 11 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b8 box5375_11_gram15_run8_eq (run_from_eq row5375Orientation.signs 8 3 0x6541652164b8b4a851b75187b1a681a67196b184a164 box5375_11_gram15_run16_eq (box5375_11_gram15_run24_eq)))

def box5375_11_gram15 : Tree 12 := .close 27 0x6541652164b8b4a851b75187b1a681a67196b184a164b1549154a17397ba96ba95baa4b9a6b865b864b854b8b7a876a8b5a8b4a8a3b7
private theorem box5375_11_gram15_checked : box5375_11_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram15_run (by decide +kernel)

private def box5375_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram14_right.bind (run row5375Orientation.signs 8 0xa18771a6a1867685a1648154a17371535162a6b865b864b8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_11_gram16_run0 : Option (Grid 12) := box5375_11_gram16_run0Rows.map Grid.ofRows
private theorem box5375_11_gram16_run0_eq : (box5375_11_gram14_right.bind (run row5375Orientation.signs 8 0xa18771a6a1867685a1648154a17371535162a6b865b864b8b5a8b4a8a3b7)) = box5375_11_gram16_run0 := by decide +kernel

private def box5375_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram16_run0.bind (run row5375Orientation.signs 7 0xa18771a6a1867685a1648154a173))).map Grid.toRows)
private def box5375_11_gram16_run8 : Option (Grid 12) := box5375_11_gram16_run8Rows.map Grid.ofRows
private theorem box5375_11_gram16_run8_eq : (box5375_11_gram16_run0.bind (run row5375Orientation.signs 7 0xa18771a6a1867685a1648154a173)) = box5375_11_gram16_run8 := by decide +kernel

private theorem box5375_11_gram16_run : box5375_11_gram14_right.bind (run row5375Orientation.signs 15 0xa18771a6a1867685a1648154a17371535162a6b865b864b8b5a8b4a8a3b7) = box5375_11_gram16_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0xa18771a6a1867685a1648154a17371535162a6b865b864b8b5a8b4a8a3b7 box5375_11_gram16_run0_eq (box5375_11_gram16_run8_eq)

def box5375_11_gram16 : Tree 12 := .close 15 0xa18771a6a1867685a1648154a17371535162a6b865b864b8b5a8b4a8a3b7
private theorem box5375_11_gram16_checked : box5375_11_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram16_run (by decide +kernel)

def box5375_11_gram14 : Tree 12 := .split 3 0x64a881a6a6b8 10 11 (-83751720443759) box5375_11_gram15 box5375_11_gram16
private theorem box5375_11_gram14_checked : box5375_11_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram14_run box5375_11_gram14_left_eq box5375_11_gram14_right_eq box5375_11_gram15_checked box5375_11_gram16_checked

def box5375_11_gram12 : Tree 12 := .split 11 0xb376a685a154516265b8b5a8a3b7b5a7a4b9b7a8b4a8 6 8 (-94017899261327) box5375_11_gram13 box5375_11_gram14
private theorem box5375_11_gram12_checked : box5375_11_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_11_gram12_run box5375_11_gram12_left_eq box5375_11_gram12_right_eq box5375_11_gram13_checked box5375_11_gram14_checked

private def box5375_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_11_gram17_run0 : Option (Grid 12) := box5375_11_gram17_run0Rows.map Grid.ofRows
private theorem box5375_11_gram17_run0_eq : (box5375_11_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_11_gram17_run0 := by decide +kernel

private def box5375_11_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram17_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_11_gram17_run8 : Option (Grid 12) := box5375_11_gram17_run8Rows.map Grid.ofRows
private theorem box5375_11_gram17_run8_eq : (box5375_11_gram17_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_11_gram17_run8 := by decide +kernel

private theorem box5375_11_gram17_run : box5375_11_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_11_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_11_gram17_run0_eq (box5375_11_gram17_run8_eq)

def box5375_11_gram17 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_11_gram17_checked : box5375_11_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram17_run (by decide +kernel)

def box5375_11_gram11 : Tree 12 := .split 0 0x0 10 11 (-64333137097539) box5375_11_gram12 box5375_11_gram17
private theorem box5375_11_gram11_checked : box5375_11_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_11_gram11_run box5375_11_gram11_left_eq box5375_11_gram11_right_eq box5375_11_gram12_checked box5375_11_gram17_checked

private theorem box5375_11_gram18_run : box5375_11_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_11_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_11_gram10_right

private def box5375_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram10_right 0 0 10 11 (-64333137097539) false).map Grid.toRows)
private def box5375_11_gram18_left : Option (Grid 12) := box5375_11_gram18_leftRows.map Grid.ofRows
private theorem box5375_11_gram18_left_eq : splitChild? row5375Orientation.signs box5375_11_gram10_right 0 0 10 11 (-64333137097539) false = box5375_11_gram18_left := by decide +kernel

private def box5375_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram10_right 0 0 10 11 (-64333137097539) true).map Grid.toRows)
private def box5375_11_gram18_right : Option (Grid 12) := box5375_11_gram18_rightRows.map Grid.ofRows
private theorem box5375_11_gram18_right_eq : splitChild? row5375Orientation.signs box5375_11_gram10_right 0 0 10 11 (-64333137097539) true = box5375_11_gram18_right := by decide +kernel

private def box5375_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram18_left.bind (run row5375Orientation.signs 8 0x76b3b376a3b783b7b5a7a4b9b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_11_gram19_run0 : Option (Grid 12) := box5375_11_gram19_run0Rows.map Grid.ofRows
private theorem box5375_11_gram19_run0_eq : (box5375_11_gram18_left.bind (run row5375Orientation.signs 8 0x76b3b376a3b783b7b5a7a4b9b7a8b5a8b4a8)) = box5375_11_gram19_run0 := by decide +kernel

private def box5375_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram19_run0.bind (run row5375Orientation.signs 1 0x76b3))).map Grid.toRows)
private def box5375_11_gram19_run8 : Option (Grid 12) := box5375_11_gram19_run8Rows.map Grid.ofRows
private theorem box5375_11_gram19_run8_eq : (box5375_11_gram19_run0.bind (run row5375Orientation.signs 1 0x76b3)) = box5375_11_gram19_run8 := by decide +kernel

private theorem box5375_11_gram19_run : box5375_11_gram18_left.bind (run row5375Orientation.signs 9 0x76b3b376a3b783b7b5a7a4b9b7a8b5a8b4a8) = box5375_11_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x76b3b376a3b783b7b5a7a4b9b7a8b5a8b4a8 box5375_11_gram19_run0_eq (box5375_11_gram19_run8_eq)

private def box5375_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram19_run8 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box5375_11_gram19_left : Option (Grid 12) := box5375_11_gram19_leftRows.map Grid.ofRows
private theorem box5375_11_gram19_left_eq : splitChild? row5375Orientation.signs box5375_11_gram19_run8 0 0 6 8 (-48336613357175) false = box5375_11_gram19_left := by decide +kernel

private def box5375_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram19_run8 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box5375_11_gram19_right : Option (Grid 12) := box5375_11_gram19_rightRows.map Grid.ofRows
private theorem box5375_11_gram19_right_eq : splitChild? row5375Orientation.signs box5375_11_gram19_run8 0 0 6 8 (-48336613357175) true = box5375_11_gram19_right := by decide +kernel

private def box5375_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram19_left.bind (run row5375Orientation.signs 7 0x96b776a8b062a6b8b286a6858261))).map Grid.toRows)
private def box5375_11_gram20_run0 : Option (Grid 12) := box5375_11_gram20_run0Rows.map Grid.ofRows
private theorem box5375_11_gram20_run0_eq : (box5375_11_gram19_left.bind (run row5375Orientation.signs 7 0x96b776a8b062a6b8b286a6858261)) = box5375_11_gram20_run0 := by decide +kernel

private theorem box5375_11_gram20_run : box5375_11_gram19_left.bind (run row5375Orientation.signs 7 0x96b776a8b062a6b8b286a6858261) = box5375_11_gram20_run0 :=
  box5375_11_gram20_run0_eq

private def box5375_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram20_run0 0 0 10 11 (-83751720443759) false).map Grid.toRows)
private def box5375_11_gram20_left : Option (Grid 12) := box5375_11_gram20_leftRows.map Grid.ofRows
private theorem box5375_11_gram20_left_eq : splitChild? row5375Orientation.signs box5375_11_gram20_run0 0 0 10 11 (-83751720443759) false = box5375_11_gram20_left := by decide +kernel

private def box5375_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram20_run0 0 0 10 11 (-83751720443759) true).map Grid.toRows)
private def box5375_11_gram20_right : Option (Grid 12) := box5375_11_gram20_rightRows.map Grid.ofRows
private theorem box5375_11_gram20_right_eq : splitChild? row5375Orientation.signs box5375_11_gram20_run0 0 0 10 11 (-83751720443759) true = box5375_11_gram20_right := by decide +kernel

private def box5375_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram20_left.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b07297ba96baa4b9a6b865b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_11_gram21_run0 : Option (Grid 12) := box5375_11_gram21_run0Rows.map Grid.ofRows
private theorem box5375_11_gram21_run0_eq : (box5375_11_gram20_left.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b07297ba96baa4b9a6b865b8b7a8b5a8b4a8)) = box5375_11_gram21_run0 := by decide +kernel

private def box5375_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram21_run0.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b072))).map Grid.toRows)
private def box5375_11_gram21_run8 : Option (Grid 12) := box5375_11_gram21_run8Rows.map Grid.ofRows
private theorem box5375_11_gram21_run8_eq : (box5375_11_gram21_run0.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b072)) = box5375_11_gram21_run8 := by decide +kernel

private def box5375_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram21_run8.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a8))).map Grid.toRows)
private def box5375_11_gram21_run16 : Option (Grid 12) := box5375_11_gram21_run16Rows.map Grid.ofRows
private theorem box5375_11_gram21_run16_eq : (box5375_11_gram21_run8.bind (run row5375Orientation.signs 8 0x51b6519691865186b1948194b184918491728162512098bab4a8)) = box5375_11_gram21_run16 := by decide +kernel

private def box5375_11_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram21_run16.bind (run row5375Orientation.signs 5 0x51b6519691865186b194))).map Grid.toRows)
private def box5375_11_gram21_run24 : Option (Grid 12) := box5375_11_gram21_run24Rows.map Grid.ofRows
private theorem box5375_11_gram21_run24_eq : (box5375_11_gram21_run16.bind (run row5375Orientation.signs 5 0x51b6519691865186b194)) = box5375_11_gram21_run24 := by decide +kernel

private theorem box5375_11_gram21_run : box5375_11_gram20_left.bind (run row5375Orientation.signs 29 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b07297ba96baa4b9a6b865b8b7a8b5a8b4a8) = box5375_11_gram21_run24 :=
  run_from_eq row5375Orientation.signs 8 21 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b07297ba96baa4b9a6b865b8b7a8b5a8b4a8 box5375_11_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 13 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b072 box5375_11_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 5 0x51b6519691865186b1948194b184918491728162512098bab4a8 box5375_11_gram21_run16_eq (box5375_11_gram21_run24_eq)))

def box5375_11_gram21 : Tree 12 := .close 29 0x51b6519691865186b1948194b184918491728162512098bab4a898b796b795b792b750b792b682b5b07297ba96baa4b9a6b865b8b7a8b5a8b4a8
private theorem box5375_11_gram21_checked : box5375_11_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram21_run (by decide +kernel)

private def box5375_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba9875826597ba96ba95baa6b865b8b5a8))).map Grid.toRows)
private def box5375_11_gram22_run0 : Option (Grid 12) := box5375_11_gram22_run0Rows.map Grid.ofRows
private theorem box5375_11_gram22_run0_eq : (box5375_11_gram20_right.bind (run row5375Orientation.signs 8 0x918681949184816298ba9875826597ba96ba95baa6b865b8b5a8)) = box5375_11_gram22_run0 := by decide +kernel

private def box5375_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram22_run0.bind (run row5375Orientation.signs 5 0x918681949184816298ba))).map Grid.toRows)
private def box5375_11_gram22_run8 : Option (Grid 12) := box5375_11_gram22_run8Rows.map Grid.ofRows
private theorem box5375_11_gram22_run8_eq : (box5375_11_gram22_run0.bind (run row5375Orientation.signs 5 0x918681949184816298ba)) = box5375_11_gram22_run8 := by decide +kernel

private theorem box5375_11_gram22_run : box5375_11_gram20_right.bind (run row5375Orientation.signs 13 0x918681949184816298ba9875826597ba96ba95baa6b865b8b5a8) = box5375_11_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x918681949184816298ba9875826597ba96ba95baa6b865b8b5a8 box5375_11_gram22_run0_eq (box5375_11_gram22_run8_eq)

def box5375_11_gram22 : Tree 12 := .close 13 0x918681949184816298ba9875826597ba96ba95baa6b865b8b5a8
private theorem box5375_11_gram22_checked : box5375_11_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram22_run (by decide +kernel)

def box5375_11_gram20 : Tree 12 := .split 7 0x96b776a8b062a6b8b286a6858261 10 11 (-83751720443759) box5375_11_gram21 box5375_11_gram22
private theorem box5375_11_gram20_checked : box5375_11_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box5375_11_gram20_run box5375_11_gram20_left_eq box5375_11_gram20_right_eq box5375_11_gram21_checked box5375_11_gram22_checked

private def box5375_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram19_right.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b57685a38583658265a6b865b864b8a685))).map Grid.toRows)
private def box5375_11_gram23_run0 : Option (Grid 12) := box5375_11_gram23_run0Rows.map Grid.ofRows
private theorem box5375_11_gram23_run0_eq : (box5375_11_gram19_right.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b57685a38583658265a6b865b864b8a685)) = box5375_11_gram23_run0 := by decide +kernel

private def box5375_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run0.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b5))).map Grid.toRows)
private def box5375_11_gram23_run8 : Option (Grid 12) := box5375_11_gram23_run8Rows.map Grid.ofRows
private theorem box5375_11_gram23_run8_eq : (box5375_11_gram23_run0.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b5)) = box5375_11_gram23_run8 := by decide +kernel

private def box5375_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run8.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3))).map Grid.toRows)
private def box5375_11_gram23_run16 : Option (Grid 12) := box5375_11_gram23_run16Rows.map Grid.ofRows
private theorem box5375_11_gram23_run16_eq : (box5375_11_gram23_run8.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3)) = box5375_11_gram23_run16 := by decide +kernel

private def box5375_11_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run16.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a4))).map Grid.toRows)
private def box5375_11_gram23_run24 : Option (Grid 12) := box5375_11_gram23_run24Rows.map Grid.ofRows
private theorem box5375_11_gram23_run24_eq : (box5375_11_gram23_run16.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a4)) = box5375_11_gram23_run24 := by decide +kernel

private def box5375_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run24.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3))).map Grid.toRows)
private def box5375_11_gram23_run32 : Option (Grid 12) := box5375_11_gram23_run32Rows.map Grid.ofRows
private theorem box5375_11_gram23_run32_eq : (box5375_11_gram23_run24.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3)) = box5375_11_gram23_run32 := by decide +kernel

private def box5375_11_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run32.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130))).map Grid.toRows)
private def box5375_11_gram23_run40 : Option (Grid 12) := box5375_11_gram23_run40Rows.map Grid.ofRows
private theorem box5375_11_gram23_run40_eq : (box5375_11_gram23_run32.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130)) = box5375_11_gram23_run40 := by decide +kernel

private def box5375_11_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run40.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687))).map Grid.toRows)
private def box5375_11_gram23_run48 : Option (Grid 12) := box5375_11_gram23_run48Rows.map Grid.ofRows
private theorem box5375_11_gram23_run48_eq : (box5375_11_gram23_run40.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687)) = box5375_11_gram23_run48 := by decide +kernel

private def box5375_11_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run48.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b3))).map Grid.toRows)
private def box5375_11_gram23_run56 : Option (Grid 12) := box5375_11_gram23_run56Rows.map Grid.ofRows
private theorem box5375_11_gram23_run56_eq : (box5375_11_gram23_run48.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b3)) = box5375_11_gram23_run56 := by decide +kernel

private def box5375_11_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run56.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b8))).map Grid.toRows)
private def box5375_11_gram23_run64 : Option (Grid 12) := box5375_11_gram23_run64Rows.map Grid.ofRows
private theorem box5375_11_gram23_run64_eq : (box5375_11_gram23_run56.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b8)) = box5375_11_gram23_run64 := by decide +kernel

private def box5375_11_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run64.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a6))).map Grid.toRows)
private def box5375_11_gram23_run72 : Option (Grid 12) := box5375_11_gram23_run72Rows.map Grid.ofRows
private theorem box5375_11_gram23_run72_eq : (box5375_11_gram23_run64.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a6)) = box5375_11_gram23_run72 := by decide +kernel

private def box5375_11_gram23_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run72.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b35142826142514021))).map Grid.toRows)
private def box5375_11_gram23_run80 : Option (Grid 12) := box5375_11_gram23_run80Rows.map Grid.ofRows
private theorem box5375_11_gram23_run80_eq : (box5375_11_gram23_run72.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b35142826142514021)) = box5375_11_gram23_run80 := by decide +kernel

private def box5375_11_gram23_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run80.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6))).map Grid.toRows)
private def box5375_11_gram23_run88 : Option (Grid 12) := box5375_11_gram23_run88Rows.map Grid.ofRows
private theorem box5375_11_gram23_run88_eq : (box5375_11_gram23_run80.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6)) = box5375_11_gram23_run88 := by decide +kernel

private def box5375_11_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run88.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b45364536452826143514251))).map Grid.toRows)
private def box5375_11_gram23_run96 : Option (Grid 12) := box5375_11_gram23_run96Rows.map Grid.ofRows
private theorem box5375_11_gram23_run96_eq : (box5375_11_gram23_run88.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b45364536452826143514251)) = box5375_11_gram23_run96 := by decide +kernel

private def box5375_11_gram23_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run96.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6))).map Grid.toRows)
private def box5375_11_gram23_run104 : Option (Grid 12) := box5375_11_gram23_run104Rows.map Grid.ofRows
private theorem box5375_11_gram23_run104_eq : (box5375_11_gram23_run96.bind (run row5375Orientation.signs 8 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6)) = box5375_11_gram23_run104 := by decide +kernel

private def box5375_11_gram23_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram23_run104.bind (run row5375Orientation.signs 4 0x43212130321043ba))).map Grid.toRows)
private def box5375_11_gram23_run112 : Option (Grid 12) := box5375_11_gram23_run112Rows.map Grid.ofRows
private theorem box5375_11_gram23_run112_eq : (box5375_11_gram23_run104.bind (run row5375Orientation.signs 4 0x43212130321043ba)) = box5375_11_gram23_run112 := by decide +kernel

private theorem box5375_11_gram23_run : box5375_11_gram19_right.bind (run row5375Orientation.signs 116 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b57685a38583658265a6b865b864b8a685) = box5375_11_gram23_run112 :=
  run_from_eq row5375Orientation.signs 8 108 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b57685a38583658265a6b865b864b8a685 box5375_11_gram23_run0_eq (run_from_eq row5375Orientation.signs 8 100 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b5 box5375_11_gram23_run8_eq (run_from_eq row5375Orientation.signs 8 92 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3 box5375_11_gram23_run16_eq (run_from_eq row5375Orientation.signs 8 84 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a4 box5375_11_gram23_run24_eq (run_from_eq row5375Orientation.signs 8 76 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3 box5375_11_gram23_run32_eq (run_from_eq row5375Orientation.signs 8 68 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130 box5375_11_gram23_run40_eq (run_from_eq row5375Orientation.signs 8 60 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687 box5375_11_gram23_run48_eq (run_from_eq row5375Orientation.signs 8 52 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b3 box5375_11_gram23_run56_eq (run_from_eq row5375Orientation.signs 8 44 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b8 box5375_11_gram23_run64_eq (run_from_eq row5375Orientation.signs 8 36 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a6 box5375_11_gram23_run72_eq (run_from_eq row5375Orientation.signs 8 28 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b35142826142514021 box5375_11_gram23_run80_eq (run_from_eq row5375Orientation.signs 8 20 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6 box5375_11_gram23_run88_eq (run_from_eq row5375Orientation.signs 8 12 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b45364536452826143514251 box5375_11_gram23_run96_eq (run_from_eq row5375Orientation.signs 8 4 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6 box5375_11_gram23_run104_eq (box5375_11_gram23_run112_eq))))))))))))))

def box5375_11_gram23 : Tree 12 := .close 116 0x43212130321043baa4b9b4a942b832b7a38721b6b3a683a6a486b184b453645364528261435142512130431032b7a687a3875387b3a683a6b28643b5816576b351428261425140212130321042b832b7a687a3875387b3a683a6b28676b3514282612130321042b832b7a687a387b3a683a6b286816576b35142826142512130321042b832b7a687a38783a6b286b37676b3816282612130321076a832b7a687a38783a6b37676b3213076a832b7a687b2865186b37651a476b3826176a8a687a186b376a15476b3a173816276a883a7a687a387b37664b57685a38583658265a6b865b864b8a685
private theorem box5375_11_gram23_checked : box5375_11_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram23_run (by decide +kernel)

def box5375_11_gram19 : Tree 12 := .split 9 0x76b3b376a3b783b7b5a7a4b9b7a8b5a8b4a8 6 8 (-48336613357175) box5375_11_gram20 box5375_11_gram23
private theorem box5375_11_gram19_checked : box5375_11_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box5375_11_gram19_run box5375_11_gram19_left_eq box5375_11_gram19_right_eq box5375_11_gram20_checked box5375_11_gram23_checked

private def box5375_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram18_right.bind (run row5375Orientation.signs 7 0xb184816282b5b495b7a8b5a8b5a7))).map Grid.toRows)
private def box5375_11_gram24_run0 : Option (Grid 12) := box5375_11_gram24_run0Rows.map Grid.ofRows
private theorem box5375_11_gram24_run0_eq : (box5375_11_gram18_right.bind (run row5375Orientation.signs 7 0xb184816282b5b495b7a8b5a8b5a7)) = box5375_11_gram24_run0 := by decide +kernel

private theorem box5375_11_gram24_run : box5375_11_gram18_right.bind (run row5375Orientation.signs 7 0xb184816282b5b495b7a8b5a8b5a7) = box5375_11_gram24_run0 :=
  box5375_11_gram24_run0_eq

private def box5375_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram24_run0 0 0 6 8 (-48336613357175) false).map Grid.toRows)
private def box5375_11_gram24_left : Option (Grid 12) := box5375_11_gram24_leftRows.map Grid.ofRows
private theorem box5375_11_gram24_left_eq : splitChild? row5375Orientation.signs box5375_11_gram24_run0 0 0 6 8 (-48336613357175) false = box5375_11_gram24_left := by decide +kernel

private def box5375_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_11_gram24_run0 0 0 6 8 (-48336613357175) true).map Grid.toRows)
private def box5375_11_gram24_right : Option (Grid 12) := box5375_11_gram24_rightRows.map Grid.ofRows
private theorem box5375_11_gram24_right_eq : splitChild? row5375Orientation.signs box5375_11_gram24_run0 0 0 6 8 (-48336613357175) true = box5375_11_gram24_right := by decide +kernel

private def box5375_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram24_left.bind (run row5375Orientation.signs 8 0x6052653260323261321065b821b6b286b2858261))).map Grid.toRows)
private def box5375_11_gram25_run0 : Option (Grid 12) := box5375_11_gram25_run0Rows.map Grid.ofRows
private theorem box5375_11_gram25_run0_eq : (box5375_11_gram24_left.bind (run row5375Orientation.signs 8 0x6052653260323261321065b821b6b286b2858261)) = box5375_11_gram25_run0 := by decide +kernel

private def box5375_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram25_run0.bind (run row5375Orientation.signs 2 0x60526532))).map Grid.toRows)
private def box5375_11_gram25_run8 : Option (Grid 12) := box5375_11_gram25_run8Rows.map Grid.ofRows
private theorem box5375_11_gram25_run8_eq : (box5375_11_gram25_run0.bind (run row5375Orientation.signs 2 0x60526532)) = box5375_11_gram25_run8 := by decide +kernel

private theorem box5375_11_gram25_run : box5375_11_gram24_left.bind (run row5375Orientation.signs 10 0x6052653260323261321065b821b6b286b2858261) = box5375_11_gram25_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x6052653260323261321065b821b6b286b2858261 box5375_11_gram25_run0_eq (box5375_11_gram25_run8_eq)

def box5375_11_gram25 : Tree 12 := .close 10 0x6052653260323261321065b821b6b286b2858261
private theorem box5375_11_gram25_checked : box5375_11_gram25.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box5375_11_gram25_run (by decide +kernel)

private def box5375_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram24_right.bind (run row5375Orientation.signs 8 0x7132723171b0321021b67285b072b162b0626132826132612130321021b6b2868261))).map Grid.toRows)
private def box5375_11_gram26_run0 : Option (Grid 12) := box5375_11_gram26_run0Rows.map Grid.ofRows
private theorem box5375_11_gram26_run0_eq : (box5375_11_gram24_right.bind (run row5375Orientation.signs 8 0x7132723171b0321021b67285b072b162b0626132826132612130321021b6b2868261)) = box5375_11_gram26_run0 := by decide +kernel

private def box5375_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram26_run0.bind (run row5375Orientation.signs 8 0x7132723171b0321021b67285b072b162b062))).map Grid.toRows)
private def box5375_11_gram26_run8 : Option (Grid 12) := box5375_11_gram26_run8Rows.map Grid.ofRows
private theorem box5375_11_gram26_run8_eq : (box5375_11_gram26_run0.bind (run row5375Orientation.signs 8 0x7132723171b0321021b67285b072b162b062)) = box5375_11_gram26_run8 := by decide +kernel

private def box5375_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_11_gram26_run8.bind (run row5375Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5375_11_gram26_run16 : Option (Grid 12) := box5375_11_gram26_run16Rows.map Grid.ofRows
private theorem box5375_11_gram26_run16_eq : (box5375_11_gram26_run8.bind (run row5375Orientation.signs 1 0x7132)) = box5375_11_gram26_run16 := by decide +kernel

private theorem box5375_11_gram26_run : box5375_11_gram24_right.bind (run row5375Orientation.signs 17 0x7132723171b0321021b67285b072b162b0626132826132612130321021b6b2868261) = box5375_11_gram26_run16 :=
  run_from_eq row5375Orientation.signs 8 9 0x7132723171b0321021b67285b072b162b0626132826132612130321021b6b2868261 box5375_11_gram26_run0_eq (run_from_eq row5375Orientation.signs 8 1 0x7132723171b0321021b67285b072b162b062 box5375_11_gram26_run8_eq (box5375_11_gram26_run16_eq))

def box5375_11_gram26 : Tree 12 := .close 17 0x7132723171b0321021b67285b072b162b0626132826132612130321021b6b2868261
private theorem box5375_11_gram26_checked : box5375_11_gram26.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box5375_11_gram26_run (by decide +kernel)

def box5375_11_gram24 : Tree 12 := .split 7 0xb184816282b5b495b7a8b5a8b5a7 6 8 (-48336613357175) box5375_11_gram25 box5375_11_gram26
private theorem box5375_11_gram24_checked : box5375_11_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram24_run box5375_11_gram24_left_eq box5375_11_gram24_right_eq box5375_11_gram25_checked box5375_11_gram26_checked

def box5375_11_gram18 : Tree 12 := .split 0 0x0 10 11 (-64333137097539) box5375_11_gram19 box5375_11_gram24
private theorem box5375_11_gram18_checked : box5375_11_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram18_run box5375_11_gram18_left_eq box5375_11_gram18_right_eq box5375_11_gram19_checked box5375_11_gram24_checked

def box5375_11_gram10 : Tree 12 := .split 0 0x0 6 8 (-71177256309251) box5375_11_gram11 box5375_11_gram18
private theorem box5375_11_gram10_checked : box5375_11_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram10_run box5375_11_gram10_left_eq box5375_11_gram10_right_eq box5375_11_gram11_checked box5375_11_gram18_checked

def box5375_11_gram8 : Tree 12 := .split 17 0x60323210213032103261213032103261213032103261213032103261213032103261 10 11 (-103170303789979) box5375_11_gram9 box5375_11_gram10
private theorem box5375_11_gram8_checked : box5375_11_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_11_gram8_run box5375_11_gram8_left_eq box5375_11_gram8_right_eq box5375_11_gram9_checked box5375_11_gram10_checked

def box5375_11_gram0 : Tree 12 := .split 13 0x2130716374a8ba8776b3b0735163657232614031213051203210 6 8 (-116858542213403) box5375_11_gram1 box5375_11_gram8
private theorem box5375_11_gram0_checked : box5375_11_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_11_start = true :=
  Tree.checkToFrom_split_eq box5375_11_gram0_run box5375_11_gram0_left_eq box5375_11_gram0_right_eq box5375_11_gram1_checked box5375_11_gram8_checked

def box5375_11 : CoherenceTree 12 := .box box5375_11_gram0

theorem box5375_11_checked : box5375_11.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5375_11_gram0)
    box5375_11_start_eq box5375_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
