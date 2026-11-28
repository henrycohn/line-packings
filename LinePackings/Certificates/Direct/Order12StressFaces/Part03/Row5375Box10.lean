module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box5375_10_start : Option (Grid 12) := box5375_10_startRows.map Grid.ofRows
private theorem box5375_10_start_eq : (some (angleStart row5375Pattern row5375Cuts (207482242207841, 207851678114774))) = box5375_10_start := by decide +kernel

private def box5375_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_start.bind (run row5375Orientation.signs 8 0x3261213074a8ba87b073516365723261403121305120))).map Grid.toRows)
private def box5375_10_gram0_run0 : Option (Grid 12) := box5375_10_gram0_run0Rows.map Grid.ofRows
private theorem box5375_10_gram0_run0_eq : (box5375_10_start.bind (run row5375Orientation.signs 8 0x3261213074a8ba87b073516365723261403121305120)) = box5375_10_gram0_run0 := by decide +kernel

private def box5375_10_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram0_run0.bind (run row5375Orientation.signs 3 0x3261213074a8))).map Grid.toRows)
private def box5375_10_gram0_run8 : Option (Grid 12) := box5375_10_gram0_run8Rows.map Grid.ofRows
private theorem box5375_10_gram0_run8_eq : (box5375_10_gram0_run0.bind (run row5375Orientation.signs 3 0x3261213074a8)) = box5375_10_gram0_run8 := by decide +kernel

private theorem box5375_10_gram0_run : box5375_10_start.bind (run row5375Orientation.signs 11 0x3261213074a8ba87b073516365723261403121305120) = box5375_10_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 3 0x3261213074a8ba87b073516365723261403121305120 box5375_10_gram0_run0_eq (box5375_10_gram0_run8_eq)

private def box5375_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram0_run8 0 0 6 8 (-116128698489512) false).map Grid.toRows)
private def box5375_10_gram0_left : Option (Grid 12) := box5375_10_gram0_leftRows.map Grid.ofRows
private theorem box5375_10_gram0_left_eq : splitChild? row5375Orientation.signs box5375_10_gram0_run8 0 0 6 8 (-116128698489512) false = box5375_10_gram0_left := by decide +kernel

private def box5375_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram0_run8 0 0 6 8 (-116128698489512) true).map Grid.toRows)
private def box5375_10_gram0_right : Option (Grid 12) := box5375_10_gram0_rightRows.map Grid.ofRows
private theorem box5375_10_gram0_right_eq : splitChild? row5375Orientation.signs box5375_10_gram0_run8 0 0 6 8 (-116128698489512) true = box5375_10_gram0_right := by decide +kernel

private def box5375_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram0_left.bind (run row5375Orientation.signs 8 0x6032213032103261213032103261213032103261a68721303210))).map Grid.toRows)
private def box5375_10_gram1_run0 : Option (Grid 12) := box5375_10_gram1_run0Rows.map Grid.ofRows
private theorem box5375_10_gram1_run0_eq : (box5375_10_gram0_left.bind (run row5375Orientation.signs 8 0x6032213032103261213032103261213032103261a68721303210)) = box5375_10_gram1_run0 := by decide +kernel

private def box5375_10_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram1_run0.bind (run row5375Orientation.signs 5 0x60322130321032612130))).map Grid.toRows)
private def box5375_10_gram1_run8 : Option (Grid 12) := box5375_10_gram1_run8Rows.map Grid.ofRows
private theorem box5375_10_gram1_run8_eq : (box5375_10_gram1_run0.bind (run row5375Orientation.signs 5 0x60322130321032612130)) = box5375_10_gram1_run8 := by decide +kernel

private theorem box5375_10_gram1_run : box5375_10_gram0_left.bind (run row5375Orientation.signs 13 0x6032213032103261213032103261213032103261a68721303210) = box5375_10_gram1_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x6032213032103261213032103261213032103261a68721303210 box5375_10_gram1_run0_eq (box5375_10_gram1_run8_eq)

private def box5375_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram1_run8 0 0 10 11 (-103361440677755) false).map Grid.toRows)
private def box5375_10_gram1_left : Option (Grid 12) := box5375_10_gram1_leftRows.map Grid.ofRows
private theorem box5375_10_gram1_left_eq : splitChild? row5375Orientation.signs box5375_10_gram1_run8 0 0 10 11 (-103361440677755) false = box5375_10_gram1_left := by decide +kernel

private def box5375_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram1_run8 0 0 10 11 (-103361440677755) true).map Grid.toRows)
private def box5375_10_gram1_right : Option (Grid 12) := box5375_10_gram1_rightRows.map Grid.ofRows
private theorem box5375_10_gram1_right_eq : splitChild? row5375Orientation.signs box5375_10_gram1_run8 0 0 10 11 (-103361440677755) true = box5375_10_gram1_right := by decide +kernel

private def box5375_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram1_left.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a854a874a5ba84a4b9b7a9b4a9b5a8b4a8))).map Grid.toRows)
private def box5375_10_gram2_run0 : Option (Grid 12) := box5375_10_gram2_run0Rows.map Grid.ofRows
private theorem box5375_10_gram2_run0_eq : (box5375_10_gram1_left.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a854a874a5ba84a4b9b7a9b4a9b5a8b4a8)) = box5375_10_gram2_run0 := by decide +kernel

private def box5375_10_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram2_run0.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a8))).map Grid.toRows)
private def box5375_10_gram2_run8 : Option (Grid 12) := box5375_10_gram2_run8Rows.map Grid.ofRows
private theorem box5375_10_gram2_run8_eq : (box5375_10_gram2_run0.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a8)) = box5375_10_gram2_run8 := by decide +kernel

private def box5375_10_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram2_run8.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b7))).map Grid.toRows)
private def box5375_10_gram2_run16 : Option (Grid 12) := box5375_10_gram2_run16Rows.map Grid.ofRows
private theorem box5375_10_gram2_run16_eq : (box5375_10_gram2_run8.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b7)) = box5375_10_gram2_run16 := by decide +kernel

private def box5375_10_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram2_run16.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a55184))).map Grid.toRows)
private def box5375_10_gram2_run24 : Option (Grid 12) := box5375_10_gram2_run24Rows.map Grid.ofRows
private theorem box5375_10_gram2_run24_eq : (box5375_10_gram2_run16.bind (run row5375Orientation.signs 8 0xb165b184517451648154715451626452654271424251654142a882a55184)) = box5375_10_gram2_run24 := by decide +kernel

private def box5375_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram2_run24.bind (run row5375Orientation.signs 7 0xb165b18451745164815471545162))).map Grid.toRows)
private def box5375_10_gram2_run32 : Option (Grid 12) := box5375_10_gram2_run32Rows.map Grid.ofRows
private theorem box5375_10_gram2_run32_eq : (box5375_10_gram2_run24.bind (run row5375Orientation.signs 7 0xb165b18451745164815471545162)) = box5375_10_gram2_run32 := by decide +kernel

private theorem box5375_10_gram2_run : box5375_10_gram1_left.bind (run row5375Orientation.signs 39 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a854a874a5ba84a4b9b7a9b4a9b5a8b4a8) = box5375_10_gram2_run32 :=
  run_from_eq row5375Orientation.signs 8 31 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a854a874a5ba84a4b9b7a9b4a9b5a8b4a8 box5375_10_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 23 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a8 box5375_10_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 15 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b7 box5375_10_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 7 0xb165b184517451648154715451626452654271424251654142a882a55184 box5375_10_gram2_run24_eq (box5375_10_gram2_run32_eq))))

def box5375_10_gram2 : Tree 12 := .close 39 0xb165b184517451648154715451626452654271424251654142a882a551848174a2545142425164b874a854a886b765b742a5518481747163a4b976b874a854a874a5ba84a4b9b7a9b4a9b5a8b4a8
private theorem box5375_10_gram2_checked : box5375_10_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram2_run (by decide +kernel)

private theorem box5375_10_gram3_run : box5375_10_gram1_right.bind (run row5375Orientation.signs 0 0x0) = box5375_10_gram1_right :=
  run_from_zero row5375Orientation.signs 0 box5375_10_gram1_right

private def box5375_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram1_right 0 0 6 8 (-161990188302143) false).map Grid.toRows)
private def box5375_10_gram3_left : Option (Grid 12) := box5375_10_gram3_leftRows.map Grid.ofRows
private theorem box5375_10_gram3_left_eq : splitChild? row5375Orientation.signs box5375_10_gram1_right 0 0 6 8 (-161990188302143) false = box5375_10_gram3_left := by decide +kernel

private def box5375_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram1_right 0 0 6 8 (-161990188302143) true).map Grid.toRows)
private def box5375_10_gram3_right : Option (Grid 12) := box5375_10_gram3_rightRows.map Grid.ofRows
private theorem box5375_10_gram3_right_eq : splitChild? row5375Orientation.signs box5375_10_gram1_right 0 0 6 8 (-161990188302143) true = box5375_10_gram3_right := by decide +kernel

private def box5375_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_10_gram4_run0 : Option (Grid 12) := box5375_10_gram4_run0Rows.map Grid.ofRows
private theorem box5375_10_gram4_run0_eq : (box5375_10_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_10_gram4_run0 := by decide +kernel

private theorem box5375_10_gram4_run : box5375_10_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_10_gram4_run0 :=
  box5375_10_gram4_run0_eq

def box5375_10_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_10_gram4_checked : box5375_10_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram4_run (by decide +kernel)

private theorem box5375_10_gram5_run : box5375_10_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_10_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_10_gram3_right

private def box5375_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram3_right 0 0 10 11 (-63883579771003) false).map Grid.toRows)
private def box5375_10_gram5_left : Option (Grid 12) := box5375_10_gram5_leftRows.map Grid.ofRows
private theorem box5375_10_gram5_left_eq : splitChild? row5375Orientation.signs box5375_10_gram3_right 0 0 10 11 (-63883579771003) false = box5375_10_gram5_left := by decide +kernel

private def box5375_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram3_right 0 0 10 11 (-63883579771003) true).map Grid.toRows)
private def box5375_10_gram5_right : Option (Grid 12) := box5375_10_gram5_rightRows.map Grid.ofRows
private theorem box5375_10_gram5_right_eq : splitChild? row5375Orientation.signs box5375_10_gram3_right 0 0 10 11 (-63883579771003) true = box5375_10_gram5_right := by decide +kernel

private def box5375_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_10_gram6_run0 : Option (Grid 12) := box5375_10_gram6_run0Rows.map Grid.ofRows
private theorem box5375_10_gram6_run0_eq : (box5375_10_gram5_left.bind (run row5375Orientation.signs 8 0xb075b0635062605265b8b5a8b5a765a776b8b7a8)) = box5375_10_gram6_run0 := by decide +kernel

private def box5375_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram6_run0.bind (run row5375Orientation.signs 2 0xb075b063))).map Grid.toRows)
private def box5375_10_gram6_run8 : Option (Grid 12) := box5375_10_gram6_run8Rows.map Grid.ofRows
private theorem box5375_10_gram6_run8_eq : (box5375_10_gram6_run0.bind (run row5375Orientation.signs 2 0xb075b063)) = box5375_10_gram6_run8 := by decide +kernel

private theorem box5375_10_gram6_run : box5375_10_gram5_left.bind (run row5375Orientation.signs 10 0xb075b0635062605265b8b5a8b5a765a776b8b7a8) = box5375_10_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0xb075b0635062605265b8b5a8b5a765a776b8b7a8 box5375_10_gram6_run0_eq (box5375_10_gram6_run8_eq)

def box5375_10_gram6 : Tree 12 := .close 10 0xb075b0635062605265b8b5a8b5a765a776b8b7a8
private theorem box5375_10_gram6_checked : box5375_10_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram6_run (by decide +kernel)

private def box5375_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7))).map Grid.toRows)
private def box5375_10_gram7_run0 : Option (Grid 12) := box5375_10_gram7_run0Rows.map Grid.ofRows
private theorem box5375_10_gram7_run0_eq : (box5375_10_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7)) = box5375_10_gram7_run0 := by decide +kernel

private theorem box5375_10_gram7_run : box5375_10_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7) = box5375_10_gram7_run0 :=
  box5375_10_gram7_run0_eq

def box5375_10_gram7 : Tree 12 := .close 5 0x65a9a6b865b8b5a8b5a7
private theorem box5375_10_gram7_checked : box5375_10_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram7_run (by decide +kernel)

def box5375_10_gram5 : Tree 12 := .split 0 0x0 10 11 (-63883579771003) box5375_10_gram6 box5375_10_gram7
private theorem box5375_10_gram5_checked : box5375_10_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram5_run box5375_10_gram5_left_eq box5375_10_gram5_right_eq box5375_10_gram6_checked box5375_10_gram7_checked

def box5375_10_gram3 : Tree 12 := .split 0 0x0 6 8 (-161990188302143) box5375_10_gram4 box5375_10_gram5
private theorem box5375_10_gram3_checked : box5375_10_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram3_run box5375_10_gram3_left_eq box5375_10_gram3_right_eq box5375_10_gram4_checked box5375_10_gram5_checked

def box5375_10_gram1 : Tree 12 := .split 13 0x6032213032103261213032103261213032103261a68721303210 10 11 (-103361440677755) box5375_10_gram2 box5375_10_gram3
private theorem box5375_10_gram1_checked : box5375_10_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_10_gram1_run box5375_10_gram1_left_eq box5375_10_gram1_right_eq box5375_10_gram2_checked box5375_10_gram3_checked

private def box5375_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram0_right.bind (run row5375Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_10_gram8_run0 : Option (Grid 12) := box5375_10_gram8_run0Rows.map Grid.ofRows
private theorem box5375_10_gram8_run0_eq : (box5375_10_gram0_right.bind (run row5375Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210326121303210326121303210)) = box5375_10_gram8_run0 := by decide +kernel

private def box5375_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram8_run0.bind (run row5375Orientation.signs 8 0x60323210213032103261213032103261213032103261))).map Grid.toRows)
private def box5375_10_gram8_run8 : Option (Grid 12) := box5375_10_gram8_run8Rows.map Grid.ofRows
private theorem box5375_10_gram8_run8_eq : (box5375_10_gram8_run0.bind (run row5375Orientation.signs 8 0x60323210213032103261213032103261213032103261)) = box5375_10_gram8_run8 := by decide +kernel

private def box5375_10_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram8_run8.bind (run row5375Orientation.signs 3 0x603232102130))).map Grid.toRows)
private def box5375_10_gram8_run16 : Option (Grid 12) := box5375_10_gram8_run16Rows.map Grid.ofRows
private theorem box5375_10_gram8_run16_eq : (box5375_10_gram8_run8.bind (run row5375Orientation.signs 3 0x603232102130)) = box5375_10_gram8_run16 := by decide +kernel

private theorem box5375_10_gram8_run : box5375_10_gram0_right.bind (run row5375Orientation.signs 19 0x6032321021303210326121303210326121303210326121303210326121303210326121303210) = box5375_10_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 11 0x6032321021303210326121303210326121303210326121303210326121303210326121303210 box5375_10_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 3 0x60323210213032103261213032103261213032103261 box5375_10_gram8_run8_eq (box5375_10_gram8_run16_eq))

private def box5375_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram8_run16 0 0 10 11 (-103361440677755) false).map Grid.toRows)
private def box5375_10_gram8_left : Option (Grid 12) := box5375_10_gram8_leftRows.map Grid.ofRows
private theorem box5375_10_gram8_left_eq : splitChild? row5375Orientation.signs box5375_10_gram8_run16 0 0 10 11 (-103361440677755) false = box5375_10_gram8_left := by decide +kernel

private def box5375_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram8_run16 0 0 10 11 (-103361440677755) true).map Grid.toRows)
private def box5375_10_gram8_right : Option (Grid 12) := box5375_10_gram8_rightRows.map Grid.ofRows
private theorem box5375_10_gram8_right_eq : splitChild? row5375Orientation.signs box5375_10_gram8_run16 0 0 10 11 (-103361440677755) true = box5375_10_gram8_right := by decide +kernel

private def box5375_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram8_left.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_10_gram9_run0 : Option (Grid 12) := box5375_10_gram9_run0Rows.map Grid.ofRows
private theorem box5375_10_gram9_run0_eq : (box5375_10_gram8_left.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8)) = box5375_10_gram9_run0 := by decide +kernel

private def box5375_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram9_run0.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a8))).map Grid.toRows)
private def box5375_10_gram9_run8 : Option (Grid 12) := box5375_10_gram9_run8Rows.map Grid.ofRows
private theorem box5375_10_gram9_run8_eq : (box5375_10_gram9_run0.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a8)) = box5375_10_gram9_run8 := by decide +kernel

private def box5375_10_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram9_run8.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b154514282614251))).map Grid.toRows)
private def box5375_10_gram9_run16 : Option (Grid 12) := box5375_10_gram9_run16Rows.map Grid.ofRows
private theorem box5375_10_gram9_run16_eq : (box5375_10_gram9_run8.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b154514282614251)) = box5375_10_gram9_run16 := by decide +kernel

private def box5375_10_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram9_run16.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5))).map Grid.toRows)
private def box5375_10_gram9_run24 : Option (Grid 12) := box5375_10_gram9_run24Rows.map Grid.ofRows
private theorem box5375_10_gram9_run24_eq : (box5375_10_gram9_run16.bind (run row5375Orientation.signs 8 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5)) = box5375_10_gram9_run24 := by decide +kernel

private def box5375_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram9_run24.bind (run row5375Orientation.signs 5 0x51b6518681a451a4b184))).map Grid.toRows)
private def box5375_10_gram9_run32 : Option (Grid 12) := box5375_10_gram9_run32Rows.map Grid.ofRows
private theorem box5375_10_gram9_run32_eq : (box5375_10_gram9_run24.bind (run row5375Orientation.signs 5 0x51b6518681a451a4b184)) = box5375_10_gram9_run32 := by decide +kernel

private theorem box5375_10_gram9_run : box5375_10_gram8_left.bind (run row5375Orientation.signs 37 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8) = box5375_10_gram9_run32 :=
  run_from_eq row5375Orientation.signs 8 29 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8 box5375_10_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 21 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a8 box5375_10_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 13 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b154514282614251 box5375_10_gram9_run16_eq (run_from_eq row5375Orientation.signs 8 5 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5 box5375_10_gram9_run24_eq (box5375_10_gram9_run32_eq))))

def box5375_10_gram9 : Tree 12 := .close 37 0x51b6518681a451a4b18481a2a17271424251652142a851b671b5a18451848174a254b15451428261425174a854a842a5b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8
private theorem box5375_10_gram9_checked : box5375_10_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram9_run (by decide +kernel)

private theorem box5375_10_gram10_run : box5375_10_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_10_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_10_gram8_right

private def box5375_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram8_right 0 0 6 8 (-70267208676881) false).map Grid.toRows)
private def box5375_10_gram10_left : Option (Grid 12) := box5375_10_gram10_leftRows.map Grid.ofRows
private theorem box5375_10_gram10_left_eq : splitChild? row5375Orientation.signs box5375_10_gram8_right 0 0 6 8 (-70267208676881) false = box5375_10_gram10_left := by decide +kernel

private def box5375_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram8_right 0 0 6 8 (-70267208676881) true).map Grid.toRows)
private def box5375_10_gram10_right : Option (Grid 12) := box5375_10_gram10_rightRows.map Grid.ofRows
private theorem box5375_10_gram10_right_eq : splitChild? row5375Orientation.signs box5375_10_gram8_right 0 0 6 8 (-70267208676881) true = box5375_10_gram10_right := by decide +kernel

private theorem box5375_10_gram11_run : box5375_10_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_10_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_10_gram10_left

private def box5375_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram10_left 0 0 10 11 (-63883579771003) false).map Grid.toRows)
private def box5375_10_gram11_left : Option (Grid 12) := box5375_10_gram11_leftRows.map Grid.ofRows
private theorem box5375_10_gram11_left_eq : splitChild? row5375Orientation.signs box5375_10_gram10_left 0 0 10 11 (-63883579771003) false = box5375_10_gram11_left := by decide +kernel

private def box5375_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram10_left 0 0 10 11 (-63883579771003) true).map Grid.toRows)
private def box5375_10_gram11_right : Option (Grid 12) := box5375_10_gram11_rightRows.map Grid.ofRows
private theorem box5375_10_gram11_right_eq : splitChild? row5375Orientation.signs box5375_10_gram10_left 0 0 10 11 (-63883579771003) true = box5375_10_gram11_right := by decide +kernel

private def box5375_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram11_left.bind (run row5375Orientation.signs 8 0xb376a154a17371535130a6855162506265b8b5a8a3b783b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_10_gram12_run0 : Option (Grid 12) := box5375_10_gram12_run0Rows.map Grid.ofRows
private theorem box5375_10_gram12_run0_eq : (box5375_10_gram11_left.bind (run row5375Orientation.signs 8 0xb376a154a17371535130a6855162506265b8b5a8a3b783b7b5a7a4b9b7a8b4a8)) = box5375_10_gram12_run0 := by decide +kernel

private def box5375_10_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram12_run0.bind (run row5375Orientation.signs 8 0xb376a154a17371535130a68551625062))).map Grid.toRows)
private def box5375_10_gram12_run8 : Option (Grid 12) := box5375_10_gram12_run8Rows.map Grid.ofRows
private theorem box5375_10_gram12_run8_eq : (box5375_10_gram12_run0.bind (run row5375Orientation.signs 8 0xb376a154a17371535130a68551625062)) = box5375_10_gram12_run8 := by decide +kernel

private theorem box5375_10_gram12_run : box5375_10_gram11_left.bind (run row5375Orientation.signs 16 0xb376a154a17371535130a6855162506265b8b5a8a3b783b7b5a7a4b9b7a8b4a8) = box5375_10_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0xb376a154a17371535130a6855162506265b8b5a8a3b783b7b5a7a4b9b7a8b4a8 box5375_10_gram12_run0_eq (box5375_10_gram12_run8_eq)

private def box5375_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram12_run8 0 0 6 8 (-93197953583197) false).map Grid.toRows)
private def box5375_10_gram12_left : Option (Grid 12) := box5375_10_gram12_leftRows.map Grid.ofRows
private theorem box5375_10_gram12_left_eq : splitChild? row5375Orientation.signs box5375_10_gram12_run8 0 0 6 8 (-93197953583197) false = box5375_10_gram12_left := by decide +kernel

private def box5375_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram12_run8 0 0 6 8 (-93197953583197) true).map Grid.toRows)
private def box5375_10_gram12_right : Option (Grid 12) := box5375_10_gram12_rightRows.map Grid.ofRows
private theorem box5375_10_gram12_right_eq : splitChild? row5375Orientation.signs box5375_10_gram12_run8 0 0 6 8 (-93197953583197) true = box5375_10_gram12_right := by decide +kernel

private def box5375_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram12_left.bind (run row5375Orientation.signs 8 0x40b880767685b07580754075b06380625062605265b865a8a687))).map Grid.toRows)
private def box5375_10_gram13_run0 : Option (Grid 12) := box5375_10_gram13_run0Rows.map Grid.ofRows
private theorem box5375_10_gram13_run0_eq : (box5375_10_gram12_left.bind (run row5375Orientation.signs 8 0x40b880767685b07580754075b06380625062605265b865a8a687)) = box5375_10_gram13_run0 := by decide +kernel

private def box5375_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram13_run0.bind (run row5375Orientation.signs 5 0x40b880767685b0758075))).map Grid.toRows)
private def box5375_10_gram13_run8 : Option (Grid 12) := box5375_10_gram13_run8Rows.map Grid.ofRows
private theorem box5375_10_gram13_run8_eq : (box5375_10_gram13_run0.bind (run row5375Orientation.signs 5 0x40b880767685b0758075)) = box5375_10_gram13_run8 := by decide +kernel

private theorem box5375_10_gram13_run : box5375_10_gram12_left.bind (run row5375Orientation.signs 13 0x40b880767685b07580754075b06380625062605265b865a8a687) = box5375_10_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x40b880767685b07580754075b06380625062605265b865a8a687 box5375_10_gram13_run0_eq (box5375_10_gram13_run8_eq)

def box5375_10_gram13 : Tree 12 := .close 13 0x40b880767685b07580754075b06380625062605265b865a8a687
private theorem box5375_10_gram13_checked : box5375_10_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram13_run (by decide +kernel)

private def box5375_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram12_right.bind (run row5375Orientation.signs 8 0x4031431040b840b5b07580758031837050b7b0878075806281a68265a6b865b8))).map Grid.toRows)
private def box5375_10_gram14_run0 : Option (Grid 12) := box5375_10_gram14_run0Rows.map Grid.ofRows
private theorem box5375_10_gram14_run0_eq : (box5375_10_gram12_right.bind (run row5375Orientation.signs 8 0x4031431040b840b5b07580758031837050b7b0878075806281a68265a6b865b8)) = box5375_10_gram14_run0 := by decide +kernel

private def box5375_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram14_run0.bind (run row5375Orientation.signs 8 0x4031431040b840b5b075807580318370))).map Grid.toRows)
private def box5375_10_gram14_run8 : Option (Grid 12) := box5375_10_gram14_run8Rows.map Grid.ofRows
private theorem box5375_10_gram14_run8_eq : (box5375_10_gram14_run0.bind (run row5375Orientation.signs 8 0x4031431040b840b5b075807580318370)) = box5375_10_gram14_run8 := by decide +kernel

private theorem box5375_10_gram14_run : box5375_10_gram12_right.bind (run row5375Orientation.signs 16 0x4031431040b840b5b07580758031837050b7b0878075806281a68265a6b865b8) = box5375_10_gram14_run8 :=
  run_from_eq row5375Orientation.signs 8 8 0x4031431040b840b5b07580758031837050b7b0878075806281a68265a6b865b8 box5375_10_gram14_run0_eq (box5375_10_gram14_run8_eq)

def box5375_10_gram14 : Tree 12 := .close 16 0x4031431040b840b5b07580758031837050b7b0878075806281a68265a6b865b8
private theorem box5375_10_gram14_checked : box5375_10_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram14_run (by decide +kernel)

def box5375_10_gram12 : Tree 12 := .split 16 0xb376a154a17371535130a6855162506265b8b5a8a3b783b7b5a7a4b9b7a8b4a8 6 8 (-93197953583197) box5375_10_gram13 box5375_10_gram14
private theorem box5375_10_gram12_checked : box5375_10_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_10_gram12_run box5375_10_gram12_left_eq box5375_10_gram12_right_eq box5375_10_gram13_checked box5375_10_gram14_checked

private def box5375_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_10_gram15_run0 : Option (Grid 12) := box5375_10_gram15_run0Rows.map Grid.ofRows
private theorem box5375_10_gram15_run0_eq : (box5375_10_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_10_gram15_run0 := by decide +kernel

private def box5375_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_10_gram15_run8 : Option (Grid 12) := box5375_10_gram15_run8Rows.map Grid.ofRows
private theorem box5375_10_gram15_run8_eq : (box5375_10_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_10_gram15_run8 := by decide +kernel

private theorem box5375_10_gram15_run : box5375_10_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_10_gram15_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_10_gram15_run0_eq (box5375_10_gram15_run8_eq)

def box5375_10_gram15 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_10_gram15_checked : box5375_10_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram15_run (by decide +kernel)

def box5375_10_gram11 : Tree 12 := .split 0 0x0 10 11 (-63883579771003) box5375_10_gram12 box5375_10_gram15
private theorem box5375_10_gram11_checked : box5375_10_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_10_gram11_run box5375_10_gram11_left_eq box5375_10_gram11_right_eq box5375_10_gram12_checked box5375_10_gram15_checked

private theorem box5375_10_gram16_run : box5375_10_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_10_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_10_gram10_right

private def box5375_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram10_right 0 0 10 11 (-63883579771003) false).map Grid.toRows)
private def box5375_10_gram16_left : Option (Grid 12) := box5375_10_gram16_leftRows.map Grid.ofRows
private theorem box5375_10_gram16_left_eq : splitChild? row5375Orientation.signs box5375_10_gram10_right 0 0 10 11 (-63883579771003) false = box5375_10_gram16_left := by decide +kernel

private def box5375_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram10_right 0 0 10 11 (-63883579771003) true).map Grid.toRows)
private def box5375_10_gram16_right : Option (Grid 12) := box5375_10_gram16_rightRows.map Grid.ofRows
private theorem box5375_10_gram16_right_eq : splitChild? row5375Orientation.signs box5375_10_gram10_right 0 0 10 11 (-63883579771003) true = box5375_10_gram16_right := by decide +kernel

private def box5375_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram16_left.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b58683a58265a4b965b8b7a8b5a8b4a8a3b7))).map Grid.toRows)
private def box5375_10_gram17_run0 : Option (Grid 12) := box5375_10_gram17_run0Rows.map Grid.ofRows
private theorem box5375_10_gram17_run0_eq : (box5375_10_gram16_left.bind (run row5375Orientation.signs 8 0x716376b3b37676b3b58683a58265a4b965b8b7a8b5a8b4a8a3b7)) = box5375_10_gram17_run0 := by decide +kernel

private def box5375_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram17_run0.bind (run row5375Orientation.signs 5 0x716376b3b37676b3b586))).map Grid.toRows)
private def box5375_10_gram17_run8 : Option (Grid 12) := box5375_10_gram17_run8Rows.map Grid.ofRows
private theorem box5375_10_gram17_run8_eq : (box5375_10_gram17_run0.bind (run row5375Orientation.signs 5 0x716376b3b37676b3b586)) = box5375_10_gram17_run8 := by decide +kernel

private theorem box5375_10_gram17_run : box5375_10_gram16_left.bind (run row5375Orientation.signs 13 0x716376b3b37676b3b58683a58265a4b965b8b7a8b5a8b4a8a3b7) = box5375_10_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x716376b3b37676b3b58683a58265a4b965b8b7a8b5a8b4a8a3b7 box5375_10_gram17_run0_eq (box5375_10_gram17_run8_eq)

private def box5375_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram17_run8 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box5375_10_gram17_left : Option (Grid 12) := box5375_10_gram17_leftRows.map Grid.ofRows
private theorem box5375_10_gram17_left_eq : splitChild? row5375Orientation.signs box5375_10_gram17_run8 0 0 6 8 (-47336463770566) false = box5375_10_gram17_left := by decide +kernel

private def box5375_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram17_run8 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box5375_10_gram17_right : Option (Grid 12) := box5375_10_gram17_rightRows.map Grid.ofRows
private theorem box5375_10_gram17_right_eq : splitChild? row5375Orientation.signs box5375_10_gram17_run8 0 0 6 8 (-47336463770566) true = box5375_10_gram17_right := by decide +kernel

private def box5375_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram17_left.bind (run row5375Orientation.signs 8 0x96b750b7b072b0628261b286a68581628261))).map Grid.toRows)
private def box5375_10_gram18_run0 : Option (Grid 12) := box5375_10_gram18_run0Rows.map Grid.ofRows
private theorem box5375_10_gram18_run0_eq : (box5375_10_gram17_left.bind (run row5375Orientation.signs 8 0x96b750b7b072b0628261b286a68581628261)) = box5375_10_gram18_run0 := by decide +kernel

private def box5375_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram18_run0.bind (run row5375Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box5375_10_gram18_run8 : Option (Grid 12) := box5375_10_gram18_run8Rows.map Grid.ofRows
private theorem box5375_10_gram18_run8_eq : (box5375_10_gram18_run0.bind (run row5375Orientation.signs 1 0x96b7)) = box5375_10_gram18_run8 := by decide +kernel

private theorem box5375_10_gram18_run : box5375_10_gram17_left.bind (run row5375Orientation.signs 9 0x96b750b7b072b0628261b286a68581628261) = box5375_10_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x96b750b7b072b0628261b286a68581628261 box5375_10_gram18_run0_eq (box5375_10_gram18_run8_eq)

private def box5375_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram18_run8 0 0 10 11 (-83622510224379) false).map Grid.toRows)
private def box5375_10_gram18_left : Option (Grid 12) := box5375_10_gram18_leftRows.map Grid.ofRows
private theorem box5375_10_gram18_left_eq : splitChild? row5375Orientation.signs box5375_10_gram18_run8 0 0 10 11 (-83622510224379) false = box5375_10_gram18_left := by decide +kernel

private def box5375_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram18_run8 0 0 10 11 (-83622510224379) true).map Grid.toRows)
private def box5375_10_gram18_right : Option (Grid 12) := box5375_10_gram18_rightRows.map Grid.ofRows
private theorem box5375_10_gram18_right_eq : splitChild? row5375Orientation.signs box5375_10_gram18_run8 0 0 10 11 (-83622510224379) true = box5375_10_gram18_right := by decide +kernel

private def box5375_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram18_left.bind (run row5375Orientation.signs 8 0x9186819491849172816298ba98b792b792b682b597ba96baa6b8b7a8b5a8))).map Grid.toRows)
private def box5375_10_gram19_run0 : Option (Grid 12) := box5375_10_gram19_run0Rows.map Grid.ofRows
private theorem box5375_10_gram19_run0_eq : (box5375_10_gram18_left.bind (run row5375Orientation.signs 8 0x9186819491849172816298ba98b792b792b682b597ba96baa6b8b7a8b5a8)) = box5375_10_gram19_run0 := by decide +kernel

private def box5375_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram19_run0.bind (run row5375Orientation.signs 7 0x9186819491849172816298ba98b7))).map Grid.toRows)
private def box5375_10_gram19_run8 : Option (Grid 12) := box5375_10_gram19_run8Rows.map Grid.ofRows
private theorem box5375_10_gram19_run8_eq : (box5375_10_gram19_run0.bind (run row5375Orientation.signs 7 0x9186819491849172816298ba98b7)) = box5375_10_gram19_run8 := by decide +kernel

private theorem box5375_10_gram19_run : box5375_10_gram18_left.bind (run row5375Orientation.signs 15 0x9186819491849172816298ba98b792b792b682b597ba96baa6b8b7a8b5a8) = box5375_10_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x9186819491849172816298ba98b792b792b682b597ba96baa6b8b7a8b5a8 box5375_10_gram19_run0_eq (box5375_10_gram19_run8_eq)

def box5375_10_gram19 : Tree 12 := .close 15 0x9186819491849172816298ba98b792b792b682b597ba96baa6b8b7a8b5a8
private theorem box5375_10_gram19_checked : box5375_10_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram19_run (by decide +kernel)

private def box5375_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram18_right.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba95baa6b865b864b854b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_10_gram20_run0 : Option (Grid 12) := box5375_10_gram20_run0Rows.map Grid.ofRows
private theorem box5375_10_gram20_run0_eq : (box5375_10_gram18_right.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba95baa6b865b864b854b8b7a8b5a8b4a8)) = box5375_10_gram20_run0 := by decide +kernel

private def box5375_10_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram20_run0.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba))).map Grid.toRows)
private def box5375_10_gram20_run8 : Option (Grid 12) := box5375_10_gram20_run8Rows.map Grid.ofRows
private theorem box5375_10_gram20_run8_eq : (box5375_10_gram20_run0.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba)) = box5375_10_gram20_run8 := by decide +kernel

private def box5375_10_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram20_run8.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b286))).map Grid.toRows)
private def box5375_10_gram20_run16 : Option (Grid 12) := box5375_10_gram20_run16Rows.map Grid.ofRows
private theorem box5375_10_gram20_run16_eq : (box5375_10_gram20_run8.bind (run row5375Orientation.signs 8 0x81948164647391728162431098ba74b976a892b792b6b286)) = box5375_10_gram20_run16 := by decide +kernel

private def box5375_10_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram20_run16.bind (run row5375Orientation.signs 4 0x8194816464739172))).map Grid.toRows)
private def box5375_10_gram20_run24 : Option (Grid 12) := box5375_10_gram20_run24Rows.map Grid.ofRows
private theorem box5375_10_gram20_run24_eq : (box5375_10_gram20_run16.bind (run row5375Orientation.signs 4 0x8194816464739172)) = box5375_10_gram20_run24 := by decide +kernel

private theorem box5375_10_gram20_run : box5375_10_gram18_right.bind (run row5375Orientation.signs 28 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba95baa6b865b864b854b8b7a8b5a8b4a8) = box5375_10_gram20_run24 :=
  run_from_eq row5375Orientation.signs 8 20 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba95baa6b865b864b854b8b7a8b5a8b4a8 box5375_10_gram20_run0_eq (run_from_eq row5375Orientation.signs 8 12 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba box5375_10_gram20_run8_eq (run_from_eq row5375Orientation.signs 8 4 0x81948164647391728162431098ba74b976a892b792b6b286 box5375_10_gram20_run16_eq (box5375_10_gram20_run24_eq)))

def box5375_10_gram20 : Tree 12 := .close 28 0x81948164647391728162431098ba74b976a892b792b6b28682b540b5b2859875b075506297ba96ba95baa6b865b864b854b8b7a8b5a8b4a8
private theorem box5375_10_gram20_checked : box5375_10_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram20_run (by decide +kernel)

def box5375_10_gram18 : Tree 12 := .split 9 0x96b750b7b072b0628261b286a68581628261 10 11 (-83622510224379) box5375_10_gram19 box5375_10_gram20
private theorem box5375_10_gram18_checked : box5375_10_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box5375_10_gram18_run box5375_10_gram18_left_eq box5375_10_gram18_right_eq box5375_10_gram19_checked box5375_10_gram20_checked

private def box5375_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram17_right.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a38583658265b1848162a6b865b8b186a6858265))).map Grid.toRows)
private def box5375_10_gram21_run0 : Option (Grid 12) := box5375_10_gram21_run0Rows.map Grid.ofRows
private theorem box5375_10_gram21_run0_eq : (box5375_10_gram17_right.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a38583658265b1848162a6b865b8b186a6858265)) = box5375_10_gram21_run0 := by decide +kernel

private def box5375_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run0.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365))).map Grid.toRows)
private def box5375_10_gram21_run8 : Option (Grid 12) := box5375_10_gram21_run8Rows.map Grid.ofRows
private theorem box5375_10_gram21_run8_eq : (box5375_10_gram21_run0.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365)) = box5375_10_gram21_run8 := by decide +kernel

private def box5375_10_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run8.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162))).map Grid.toRows)
private def box5375_10_gram21_run16 : Option (Grid 12) := box5375_10_gram21_run16Rows.map Grid.ofRows
private theorem box5375_10_gram21_run16_eq : (box5375_10_gram21_run8.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162)) = box5375_10_gram21_run16 := by decide +kernel

private def box5375_10_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run16.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7))).map Grid.toRows)
private def box5375_10_gram21_run24 : Option (Grid 12) := box5375_10_gram21_run24Rows.map Grid.ofRows
private theorem box5375_10_gram21_run24_eq : (box5375_10_gram21_run16.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7)) = box5375_10_gram21_run24 := by decide +kernel

private def box5375_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run24.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186))).map Grid.toRows)
private def box5375_10_gram21_run32 : Option (Grid 12) := box5375_10_gram21_run32Rows.map Grid.ofRows
private theorem box5375_10_gram21_run32_eq : (box5375_10_gram21_run24.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186)) = box5375_10_gram21_run32 := by decide +kernel

private def box5375_10_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run32.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130))).map Grid.toRows)
private def box5375_10_gram21_run40 : Option (Grid 12) := box5375_10_gram21_run40Rows.map Grid.ofRows
private theorem box5375_10_gram21_run40_eq : (box5375_10_gram21_run32.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130)) = box5375_10_gram21_run40 := by decide +kernel

private def box5375_10_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run40.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376))).map Grid.toRows)
private def box5375_10_gram21_run48 : Option (Grid 12) := box5375_10_gram21_run48Rows.map Grid.ofRows
private theorem box5375_10_gram21_run48_eq : (box5375_10_gram21_run40.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376)) = box5375_10_gram21_run48 := by decide +kernel

private def box5375_10_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run48.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b36452))).map Grid.toRows)
private def box5375_10_gram21_run56 : Option (Grid 12) := box5375_10_gram21_run56Rows.map Grid.ofRows
private theorem box5375_10_gram21_run56_eq : (box5375_10_gram21_run48.bind (run row5375Orientation.signs 8 0xb1848164645164baa4b964b9a68776b36452)) = box5375_10_gram21_run56 := by decide +kernel

private def box5375_10_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram21_run56.bind (run row5375Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5375_10_gram21_run64 : Option (Grid 12) := box5375_10_gram21_run64Rows.map Grid.ofRows
private theorem box5375_10_gram21_run64_eq : (box5375_10_gram21_run56.bind (run row5375Orientation.signs 1 0xb184)) = box5375_10_gram21_run64 := by decide +kernel

private theorem box5375_10_gram21_run : box5375_10_gram17_right.bind (run row5375Orientation.signs 65 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a38583658265b1848162a6b865b8b186a6858265) = box5375_10_gram21_run64 :=
  run_from_eq row5375Orientation.signs 8 57 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a38583658265b1848162a6b865b8b186a6858265 box5375_10_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 49 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a3858365 box5375_10_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 41 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162 box5375_10_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 33 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7 box5375_10_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 25 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186 box5375_10_gram21_run32_eq (run_from_eq row5375Orientation.signs 8 17 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130 box5375_10_gram21_run40_eq (run_from_eq row5375Orientation.signs 8 9 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376 box5375_10_gram21_run48_eq (run_from_eq row5375Orientation.signs 8 1 0xb1848164645164baa4b964b9a68776b36452 box5375_10_gram21_run56_eq (box5375_10_gram21_run64_eq))))))))

def box5375_10_gram21 : Tree 12 := .close 65 0xb1848164645164baa4b964b9a68776b364525142b45142512130321042b8b286b376b18476b3b16281625142826142512130321042b876a896b732b7a687b2865186b37651a476b381628261213076a832b7a1b7a687b286a186b37676b3a1738162826176a8a687a387b3767685a38583658265b1848162a6b865b8b186a6858265
private theorem box5375_10_gram21_checked : box5375_10_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram21_run (by decide +kernel)

def box5375_10_gram17 : Tree 12 := .split 13 0x716376b3b37676b3b58683a58265a4b965b8b7a8b5a8b4a8a3b7 6 8 (-47336463770566) box5375_10_gram18 box5375_10_gram21
private theorem box5375_10_gram17_checked : box5375_10_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box5375_10_gram17_run box5375_10_gram17_left_eq box5375_10_gram17_right_eq box5375_10_gram18_checked box5375_10_gram21_checked

private def box5375_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram16_right.bind (run row5375Orientation.signs 8 0xb162b2858261b184816282b5b495b5a8b5a7))).map Grid.toRows)
private def box5375_10_gram22_run0 : Option (Grid 12) := box5375_10_gram22_run0Rows.map Grid.ofRows
private theorem box5375_10_gram22_run0_eq : (box5375_10_gram16_right.bind (run row5375Orientation.signs 8 0xb162b2858261b184816282b5b495b5a8b5a7)) = box5375_10_gram22_run0 := by decide +kernel

private def box5375_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram22_run0.bind (run row5375Orientation.signs 1 0xb162))).map Grid.toRows)
private def box5375_10_gram22_run8 : Option (Grid 12) := box5375_10_gram22_run8Rows.map Grid.ofRows
private theorem box5375_10_gram22_run8_eq : (box5375_10_gram22_run0.bind (run row5375Orientation.signs 1 0xb162)) = box5375_10_gram22_run8 := by decide +kernel

private theorem box5375_10_gram22_run : box5375_10_gram16_right.bind (run row5375Orientation.signs 9 0xb162b2858261b184816282b5b495b5a8b5a7) = box5375_10_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0xb162b2858261b184816282b5b495b5a8b5a7 box5375_10_gram22_run0_eq (box5375_10_gram22_run8_eq)

private def box5375_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram22_run8 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box5375_10_gram22_left : Option (Grid 12) := box5375_10_gram22_leftRows.map Grid.ofRows
private theorem box5375_10_gram22_left_eq : splitChild? row5375Orientation.signs box5375_10_gram22_run8 0 0 6 8 (-47336463770566) false = box5375_10_gram22_left := by decide +kernel

private def box5375_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_10_gram22_run8 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box5375_10_gram22_right : Option (Grid 12) := box5375_10_gram22_rightRows.map Grid.ofRows
private theorem box5375_10_gram22_right_eq : splitChild? row5375Orientation.signs box5375_10_gram22_run8 0 0 6 8 (-47336463770566) true = box5375_10_gram22_right := by decide +kernel

private def box5375_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261))).map Grid.toRows)
private def box5375_10_gram23_run0 : Option (Grid 12) := box5375_10_gram23_run0Rows.map Grid.ofRows
private theorem box5375_10_gram23_run0_eq : (box5375_10_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261)) = box5375_10_gram23_run0 := by decide +kernel

private theorem box5375_10_gram23_run : box5375_10_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261) = box5375_10_gram23_run0 :=
  box5375_10_gram23_run0_eq

def box5375_10_gram23 : Tree 12 := .close 5 0x312021b6b286b2858261
private theorem box5375_10_gram23_checked : box5375_10_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box5375_10_gram23_run (by decide +kernel)

private def box5375_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_10_gram22_right.bind (run row5375Orientation.signs 8 0xb362b352b2613261321021b6b2868261))).map Grid.toRows)
private def box5375_10_gram24_run0 : Option (Grid 12) := box5375_10_gram24_run0Rows.map Grid.ofRows
private theorem box5375_10_gram24_run0_eq : (box5375_10_gram22_right.bind (run row5375Orientation.signs 8 0xb362b352b2613261321021b6b2868261)) = box5375_10_gram24_run0 := by decide +kernel

private theorem box5375_10_gram24_run : box5375_10_gram22_right.bind (run row5375Orientation.signs 8 0xb362b352b2613261321021b6b2868261) = box5375_10_gram24_run0 :=
  box5375_10_gram24_run0_eq

def box5375_10_gram24 : Tree 12 := .close 8 0xb362b352b2613261321021b6b2868261
private theorem box5375_10_gram24_checked : box5375_10_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box5375_10_gram24_run (by decide +kernel)

def box5375_10_gram22 : Tree 12 := .split 9 0xb162b2858261b184816282b5b495b5a8b5a7 6 8 (-47336463770566) box5375_10_gram23 box5375_10_gram24
private theorem box5375_10_gram22_checked : box5375_10_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram22_run box5375_10_gram22_left_eq box5375_10_gram22_right_eq box5375_10_gram23_checked box5375_10_gram24_checked

def box5375_10_gram16 : Tree 12 := .split 0 0x0 10 11 (-63883579771003) box5375_10_gram17 box5375_10_gram22
private theorem box5375_10_gram16_checked : box5375_10_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram16_run box5375_10_gram16_left_eq box5375_10_gram16_right_eq box5375_10_gram17_checked box5375_10_gram22_checked

def box5375_10_gram10 : Tree 12 := .split 0 0x0 6 8 (-70267208676881) box5375_10_gram11 box5375_10_gram16
private theorem box5375_10_gram10_checked : box5375_10_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram10_run box5375_10_gram10_left_eq box5375_10_gram10_right_eq box5375_10_gram11_checked box5375_10_gram16_checked

def box5375_10_gram8 : Tree 12 := .split 19 0x6032321021303210326121303210326121303210326121303210326121303210326121303210 10 11 (-103361440677755) box5375_10_gram9 box5375_10_gram10
private theorem box5375_10_gram8_checked : box5375_10_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_10_gram8_run box5375_10_gram8_left_eq box5375_10_gram8_right_eq box5375_10_gram9_checked box5375_10_gram10_checked

def box5375_10_gram0 : Tree 12 := .split 11 0x3261213074a8ba87b073516365723261403121305120 6 8 (-116128698489512) box5375_10_gram1 box5375_10_gram8
private theorem box5375_10_gram0_checked : box5375_10_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_10_start = true :=
  Tree.checkToFrom_split_eq box5375_10_gram0_run box5375_10_gram0_left_eq box5375_10_gram0_right_eq box5375_10_gram1_checked box5375_10_gram8_checked

def box5375_10 : CoherenceTree 12 := .box box5375_10_gram0

theorem box5375_10_checked : box5375_10.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5375_10_gram0)
    box5375_10_start_eq box5375_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
