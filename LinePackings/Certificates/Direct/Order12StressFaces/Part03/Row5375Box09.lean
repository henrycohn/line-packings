module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5375Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5375 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5375_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5375Pattern row5375Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5375_9_start : Option (Grid 12) := box5375_9_startRows.map Grid.ofRows
private theorem box5375_9_start_eq : (some (angleStart row5375Pattern row5375Cuts (207112806300908, 207482242207841))) = box5375_9_start := by decide +kernel

private def box5375_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_start.bind (run row5375Orientation.signs 8 0x32617163213074a8ba8776b3b073516365724031))).map Grid.toRows)
private def box5375_9_gram0_run0 : Option (Grid 12) := box5375_9_gram0_run0Rows.map Grid.ofRows
private theorem box5375_9_gram0_run0_eq : (box5375_9_start.bind (run row5375Orientation.signs 8 0x32617163213074a8ba8776b3b073516365724031)) = box5375_9_gram0_run0 := by decide +kernel

private def box5375_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram0_run0.bind (run row5375Orientation.signs 2 0x32617163))).map Grid.toRows)
private def box5375_9_gram0_run8 : Option (Grid 12) := box5375_9_gram0_run8Rows.map Grid.ofRows
private theorem box5375_9_gram0_run8_eq : (box5375_9_gram0_run0.bind (run row5375Orientation.signs 2 0x32617163)) = box5375_9_gram0_run8 := by decide +kernel

private theorem box5375_9_gram0_run : box5375_9_start.bind (run row5375Orientation.signs 10 0x32617163213074a8ba8776b3b073516365724031) = box5375_9_gram0_run8 :=
  run_from_eq row5375Orientation.signs 8 2 0x32617163213074a8ba8776b3b073516365724031 box5375_9_gram0_run0_eq (box5375_9_gram0_run8_eq)

private def box5375_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram0_run8 0 0 6 8 (-115399824534878) false).map Grid.toRows)
private def box5375_9_gram0_left : Option (Grid 12) := box5375_9_gram0_leftRows.map Grid.ofRows
private theorem box5375_9_gram0_left_eq : splitChild? row5375Orientation.signs box5375_9_gram0_run8 0 0 6 8 (-115399824534878) false = box5375_9_gram0_left := by decide +kernel

private def box5375_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram0_run8 0 0 6 8 (-115399824534878) true).map Grid.toRows)
private def box5375_9_gram0_right : Option (Grid 12) := box5375_9_gram0_rightRows.map Grid.ofRows
private theorem box5375_9_gram0_right_eq : splitChild? row5375Orientation.signs box5375_9_gram0_run8 0 0 6 8 (-115399824534878) true = box5375_9_gram0_right := by decide +kernel

private def box5375_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram0_left.bind (run row5375Orientation.signs 8 0x32102130603232612130321021303210326121303210326121303210326121303210a687))).map Grid.toRows)
private def box5375_9_gram1_run0 : Option (Grid 12) := box5375_9_gram1_run0Rows.map Grid.ofRows
private theorem box5375_9_gram1_run0_eq : (box5375_9_gram0_left.bind (run row5375Orientation.signs 8 0x32102130603232612130321021303210326121303210326121303210326121303210a687)) = box5375_9_gram1_run0 := by decide +kernel

private def box5375_9_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram1_run0.bind (run row5375Orientation.signs 8 0x3210213060323261213032102130321032612130))).map Grid.toRows)
private def box5375_9_gram1_run8 : Option (Grid 12) := box5375_9_gram1_run8Rows.map Grid.ofRows
private theorem box5375_9_gram1_run8_eq : (box5375_9_gram1_run0.bind (run row5375Orientation.signs 8 0x3210213060323261213032102130321032612130)) = box5375_9_gram1_run8 := by decide +kernel

private def box5375_9_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram1_run8.bind (run row5375Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box5375_9_gram1_run16 : Option (Grid 12) := box5375_9_gram1_run16Rows.map Grid.ofRows
private theorem box5375_9_gram1_run16_eq : (box5375_9_gram1_run8.bind (run row5375Orientation.signs 2 0x32102130)) = box5375_9_gram1_run16 := by decide +kernel

private theorem box5375_9_gram1_run : box5375_9_gram0_left.bind (run row5375Orientation.signs 18 0x32102130603232612130321021303210326121303210326121303210326121303210a687) = box5375_9_gram1_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0x32102130603232612130321021303210326121303210326121303210326121303210a687 box5375_9_gram1_run0_eq (run_from_eq row5375Orientation.signs 8 2 0x3210213060323261213032102130321032612130 box5375_9_gram1_run8_eq (box5375_9_gram1_run16_eq))

private def box5375_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram1_run16 0 0 10 11 (-103549509082580) false).map Grid.toRows)
private def box5375_9_gram1_left : Option (Grid 12) := box5375_9_gram1_leftRows.map Grid.ofRows
private theorem box5375_9_gram1_left_eq : splitChild? row5375Orientation.signs box5375_9_gram1_run16 0 0 10 11 (-103549509082580) false = box5375_9_gram1_left := by decide +kernel

private def box5375_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram1_run16 0 0 10 11 (-103549509082580) true).map Grid.toRows)
private def box5375_9_gram1_right : Option (Grid 12) := box5375_9_gram1_rightRows.map Grid.ofRows
private theorem box5375_9_gram1_right_eq : splitChild? row5375Orientation.signs box5375_9_gram1_run16 0 0 10 11 (-103549509082580) true = box5375_9_gram1_right := by decide +kernel

private def box5375_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram1_left.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174a4b974a854a874a5ba84a4b9b4a9b4a8))).map Grid.toRows)
private def box5375_9_gram2_run0 : Option (Grid 12) := box5375_9_gram2_run0Rows.map Grid.ofRows
private theorem box5375_9_gram2_run0_eq : (box5375_9_gram1_left.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174a4b974a854a874a5ba84a4b9b4a9b4a8)) = box5375_9_gram2_run0 := by decide +kernel

private def box5375_9_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram2_run0.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174))).map Grid.toRows)
private def box5375_9_gram2_run8 : Option (Grid 12) := box5375_9_gram2_run8Rows.map Grid.ofRows
private theorem box5375_9_gram2_run8_eq : (box5375_9_gram2_run0.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174)) = box5375_9_gram2_run8 := by decide +kernel

private def box5375_9_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram2_run8.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a2545142))).map Grid.toRows)
private def box5375_9_gram2_run16 : Option (Grid 12) := box5375_9_gram2_run16Rows.map Grid.ofRows
private theorem box5375_9_gram2_run16_eq : (box5375_9_gram2_run8.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321431042a8438782a551848174a2545142)) = box5375_9_gram2_run16 := by decide +kernel

private def box5375_9_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram2_run16.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321))).map Grid.toRows)
private def box5375_9_gram2_run24 : Option (Grid 12) := box5375_9_gram2_run24Rows.map Grid.ofRows
private theorem box5375_9_gram2_run24_eq : (box5375_9_gram2_run16.bind (run row5375Orientation.signs 8 0x104340724352704243514251324140314321)) = box5375_9_gram2_run24 := by decide +kernel

private def box5375_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram2_run24.bind (run row5375Orientation.signs 1 0x1043))).map Grid.toRows)
private def box5375_9_gram2_run32 : Option (Grid 12) := box5375_9_gram2_run32Rows.map Grid.ofRows
private theorem box5375_9_gram2_run32_eq : (box5375_9_gram2_run24.bind (run row5375Orientation.signs 1 0x1043)) = box5375_9_gram2_run32 := by decide +kernel

private theorem box5375_9_gram2_run : box5375_9_gram1_left.bind (run row5375Orientation.signs 33 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174a4b974a854a874a5ba84a4b9b4a9b4a8) = box5375_9_gram2_run32 :=
  run_from_eq row5375Orientation.signs 8 25 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174a4b974a854a874a5ba84a4b9b4a9b4a8 box5375_9_gram2_run0_eq (run_from_eq row5375Orientation.signs 8 17 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174 box5375_9_gram2_run8_eq (run_from_eq row5375Orientation.signs 8 9 0x104340724352704243514251324140314321431042a8438782a551848174a2545142 box5375_9_gram2_run16_eq (run_from_eq row5375Orientation.signs 8 1 0x104340724352704243514251324140314321 box5375_9_gram2_run24_eq (box5375_9_gram2_run32_eq))))

def box5375_9_gram2 : Tree 12 := .close 33 0x104340724352704243514251324140314321431042a8438782a551848174a25451424251403174a854a8438742a551848174a4b974a854a874a5ba84a4b9b4a9b4a8
private theorem box5375_9_gram2_checked : box5375_9_gram2.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram2_run (by decide +kernel)

private theorem box5375_9_gram3_run : box5375_9_gram1_right.bind (run row5375Orientation.signs 0 0x0) = box5375_9_gram1_right :=
  run_from_zero row5375Orientation.signs 0 box5375_9_gram1_right

private def box5375_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram1_right 0 0 6 8 (-161441033371360) false).map Grid.toRows)
private def box5375_9_gram3_left : Option (Grid 12) := box5375_9_gram3_leftRows.map Grid.ofRows
private theorem box5375_9_gram3_left_eq : splitChild? row5375Orientation.signs box5375_9_gram1_right 0 0 6 8 (-161441033371360) false = box5375_9_gram3_left := by decide +kernel

private def box5375_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram1_right 0 0 6 8 (-161441033371360) true).map Grid.toRows)
private def box5375_9_gram3_right : Option (Grid 12) := box5375_9_gram3_rightRows.map Grid.ofRows
private theorem box5375_9_gram3_right_eq : splitChild? row5375Orientation.signs box5375_9_gram1_right 0 0 6 8 (-161441033371360) true = box5375_9_gram3_right := by decide +kernel

private def box5375_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8))).map Grid.toRows)
private def box5375_9_gram4_run0 : Option (Grid 12) := box5375_9_gram4_run0Rows.map Grid.ofRows
private theorem box5375_9_gram4_run0_eq : (box5375_9_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8)) = box5375_9_gram4_run0 := by decide +kernel

private theorem box5375_9_gram4_run : box5375_9_gram3_left.bind (run row5375Orientation.signs 3 0x2063607276b8) = box5375_9_gram4_run0 :=
  box5375_9_gram4_run0_eq

def box5375_9_gram4 : Tree 12 := .close 3 0x2063607276b8
private theorem box5375_9_gram4_checked : box5375_9_gram4.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram4_run (by decide +kernel)

private theorem box5375_9_gram5_run : box5375_9_gram3_right.bind (run row5375Orientation.signs 0 0x0) = box5375_9_gram3_right :=
  run_from_zero row5375Orientation.signs 0 box5375_9_gram3_right

private def box5375_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram3_right 0 0 10 11 (-63433457972247) false).map Grid.toRows)
private def box5375_9_gram5_left : Option (Grid 12) := box5375_9_gram5_leftRows.map Grid.ofRows
private theorem box5375_9_gram5_left_eq : splitChild? row5375Orientation.signs box5375_9_gram3_right 0 0 10 11 (-63433457972247) false = box5375_9_gram5_left := by decide +kernel

private def box5375_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram3_right 0 0 10 11 (-63433457972247) true).map Grid.toRows)
private def box5375_9_gram5_right : Option (Grid 12) := box5375_9_gram5_rightRows.map Grid.ofRows
private theorem box5375_9_gram5_right_eq : splitChild? row5375Orientation.signs box5375_9_gram3_right 0 0 10 11 (-63433457972247) true = box5375_9_gram5_right := by decide +kernel

private def box5375_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram5_left.bind (run row5375Orientation.signs 8 0x80767685807580625062605265b8b5a8b5a765a776b8b7a8))).map Grid.toRows)
private def box5375_9_gram6_run0 : Option (Grid 12) := box5375_9_gram6_run0Rows.map Grid.ofRows
private theorem box5375_9_gram6_run0_eq : (box5375_9_gram5_left.bind (run row5375Orientation.signs 8 0x80767685807580625062605265b8b5a8b5a765a776b8b7a8)) = box5375_9_gram6_run0 := by decide +kernel

private def box5375_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram6_run0.bind (run row5375Orientation.signs 4 0x8076768580758062))).map Grid.toRows)
private def box5375_9_gram6_run8 : Option (Grid 12) := box5375_9_gram6_run8Rows.map Grid.ofRows
private theorem box5375_9_gram6_run8_eq : (box5375_9_gram6_run0.bind (run row5375Orientation.signs 4 0x8076768580758062)) = box5375_9_gram6_run8 := by decide +kernel

private theorem box5375_9_gram6_run : box5375_9_gram5_left.bind (run row5375Orientation.signs 12 0x80767685807580625062605265b8b5a8b5a765a776b8b7a8) = box5375_9_gram6_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x80767685807580625062605265b8b5a8b5a765a776b8b7a8 box5375_9_gram6_run0_eq (box5375_9_gram6_run8_eq)

def box5375_9_gram6 : Tree 12 := .close 12 0x80767685807580625062605265b8b5a8b5a765a776b8b7a8
private theorem box5375_9_gram6_checked : box5375_9_gram6.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram6_run (by decide +kernel)

private def box5375_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7))).map Grid.toRows)
private def box5375_9_gram7_run0 : Option (Grid 12) := box5375_9_gram7_run0Rows.map Grid.ofRows
private theorem box5375_9_gram7_run0_eq : (box5375_9_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7)) = box5375_9_gram7_run0 := by decide +kernel

private theorem box5375_9_gram7_run : box5375_9_gram5_right.bind (run row5375Orientation.signs 5 0x65a9a6b865b8b5a8b5a7) = box5375_9_gram7_run0 :=
  box5375_9_gram7_run0_eq

def box5375_9_gram7 : Tree 12 := .close 5 0x65a9a6b865b8b5a8b5a7
private theorem box5375_9_gram7_checked : box5375_9_gram7.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram7_run (by decide +kernel)

def box5375_9_gram5 : Tree 12 := .split 0 0x0 10 11 (-63433457972247) box5375_9_gram6 box5375_9_gram7
private theorem box5375_9_gram5_checked : box5375_9_gram5.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram5_run box5375_9_gram5_left_eq box5375_9_gram5_right_eq box5375_9_gram6_checked box5375_9_gram7_checked

def box5375_9_gram3 : Tree 12 := .split 0 0x0 6 8 (-161441033371360) box5375_9_gram4 box5375_9_gram5
private theorem box5375_9_gram3_checked : box5375_9_gram3.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram3_run box5375_9_gram3_left_eq box5375_9_gram3_right_eq box5375_9_gram4_checked box5375_9_gram5_checked

def box5375_9_gram1 : Tree 12 := .split 18 0x32102130603232612130321021303210326121303210326121303210326121303210a687 10 11 (-103549509082580) box5375_9_gram2 box5375_9_gram3
private theorem box5375_9_gram1_checked : box5375_9_gram1.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5375_9_gram1_run box5375_9_gram1_left_eq box5375_9_gram1_right_eq box5375_9_gram2_checked box5375_9_gram3_checked

private def box5375_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram0_right.bind (run row5375Orientation.signs 8 0x6032321021303261321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5375_9_gram8_run0 : Option (Grid 12) := box5375_9_gram8_run0Rows.map Grid.ofRows
private theorem box5375_9_gram8_run0_eq : (box5375_9_gram0_right.bind (run row5375Orientation.signs 8 0x6032321021303261321021303210326121303210326121303210326121303210326121303210)) = box5375_9_gram8_run0 := by decide +kernel

private def box5375_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram8_run0.bind (run row5375Orientation.signs 8 0x60323210213032613210213032103261213032103261))).map Grid.toRows)
private def box5375_9_gram8_run8 : Option (Grid 12) := box5375_9_gram8_run8Rows.map Grid.ofRows
private theorem box5375_9_gram8_run8_eq : (box5375_9_gram8_run0.bind (run row5375Orientation.signs 8 0x60323210213032613210213032103261213032103261)) = box5375_9_gram8_run8 := by decide +kernel

private def box5375_9_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram8_run8.bind (run row5375Orientation.signs 3 0x603232102130))).map Grid.toRows)
private def box5375_9_gram8_run16 : Option (Grid 12) := box5375_9_gram8_run16Rows.map Grid.ofRows
private theorem box5375_9_gram8_run16_eq : (box5375_9_gram8_run8.bind (run row5375Orientation.signs 3 0x603232102130)) = box5375_9_gram8_run16 := by decide +kernel

private theorem box5375_9_gram8_run : box5375_9_gram0_right.bind (run row5375Orientation.signs 19 0x6032321021303261321021303210326121303210326121303210326121303210326121303210) = box5375_9_gram8_run16 :=
  run_from_eq row5375Orientation.signs 8 11 0x6032321021303261321021303210326121303210326121303210326121303210326121303210 box5375_9_gram8_run0_eq (run_from_eq row5375Orientation.signs 8 3 0x60323210213032613210213032103261213032103261 box5375_9_gram8_run8_eq (box5375_9_gram8_run16_eq))

private def box5375_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram8_run16 0 0 10 11 (-103549509082580) false).map Grid.toRows)
private def box5375_9_gram8_left : Option (Grid 12) := box5375_9_gram8_leftRows.map Grid.ofRows
private theorem box5375_9_gram8_left_eq : splitChild? row5375Orientation.signs box5375_9_gram8_run16 0 0 10 11 (-103549509082580) false = box5375_9_gram8_left := by decide +kernel

private def box5375_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram8_run16 0 0 10 11 (-103549509082580) true).map Grid.toRows)
private def box5375_9_gram8_right : Option (Grid 12) := box5375_9_gram8_rightRows.map Grid.ofRows
private theorem box5375_9_gram8_right_eq : splitChild? row5375Orientation.signs box5375_9_gram8_run16 0 0 10 11 (-103549509082580) true = box5375_9_gram8_right := by decide +kernel

private def box5375_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram8_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8))).map Grid.toRows)
private def box5375_9_gram9_run0 : Option (Grid 12) := box5375_9_gram9_run0Rows.map Grid.ofRows
private theorem box5375_9_gram9_run0_eq : (box5375_9_gram8_left.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8)) = box5375_9_gram9_run0 := by decide +kernel

private def box5375_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram9_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a8))).map Grid.toRows)
private def box5375_9_gram9_run8 : Option (Grid 12) := box5375_9_gram9_run8Rows.map Grid.ofRows
private theorem box5375_9_gram9_run8_eq : (box5375_9_gram9_run0.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a8)) = box5375_9_gram9_run8 := by decide +kernel

private def box5375_9_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram9_run8.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b154514282614251))).map Grid.toRows)
private def box5375_9_gram9_run16 : Option (Grid 12) := box5375_9_gram9_run16Rows.map Grid.ofRows
private theorem box5375_9_gram9_run16_eq : (box5375_9_gram9_run8.bind (run row5375Orientation.signs 8 0x543243514251324142a8438751b651848174a254b154514282614251)) = box5375_9_gram9_run16 := by decide +kernel

private def box5375_9_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram9_run16.bind (run row5375Orientation.signs 6 0x543243514251324142a84387))).map Grid.toRows)
private def box5375_9_gram9_run24 : Option (Grid 12) := box5375_9_gram9_run24Rows.map Grid.ofRows
private theorem box5375_9_gram9_run24_eq : (box5375_9_gram9_run16.bind (run row5375Orientation.signs 6 0x543243514251324142a84387)) = box5375_9_gram9_run24 := by decide +kernel

private theorem box5375_9_gram9_run : box5375_9_gram8_left.bind (run row5375Orientation.signs 30 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8) = box5375_9_gram9_run24 :=
  run_from_eq row5375Orientation.signs 8 22 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8 box5375_9_gram9_run0_eq (run_from_eq row5375Orientation.signs 8 14 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a8 box5375_9_gram9_run8_eq (run_from_eq row5375Orientation.signs 8 6 0x543243514251324142a8438751b651848174a254b154514282614251 box5375_9_gram9_run16_eq (box5375_9_gram9_run24_eq)))

def box5375_9_gram9 : Tree 12 := .close 30 0x543243514251324142a8438751b651848174a254b15451428261425174a854a84275b18451848174a4b974a854a874a5ba84a4b9b4a965b8b5a8b4a8
private theorem box5375_9_gram9_checked : box5375_9_gram9.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram9_run (by decide +kernel)

private theorem box5375_9_gram10_run : box5375_9_gram8_right.bind (run row5375Orientation.signs 0 0x0) = box5375_9_gram8_right :=
  run_from_zero row5375Orientation.signs 0 box5375_9_gram8_right

private def box5375_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram8_right 0 0 6 8 (-69358615698396) false).map Grid.toRows)
private def box5375_9_gram10_left : Option (Grid 12) := box5375_9_gram10_leftRows.map Grid.ofRows
private theorem box5375_9_gram10_left_eq : splitChild? row5375Orientation.signs box5375_9_gram8_right 0 0 6 8 (-69358615698396) false = box5375_9_gram10_left := by decide +kernel

private def box5375_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram8_right 0 0 6 8 (-69358615698396) true).map Grid.toRows)
private def box5375_9_gram10_right : Option (Grid 12) := box5375_9_gram10_rightRows.map Grid.ofRows
private theorem box5375_9_gram10_right_eq : splitChild? row5375Orientation.signs box5375_9_gram8_right 0 0 6 8 (-69358615698396) true = box5375_9_gram10_right := by decide +kernel

private theorem box5375_9_gram11_run : box5375_9_gram10_left.bind (run row5375Orientation.signs 0 0x0) = box5375_9_gram10_left :=
  run_from_zero row5375Orientation.signs 0 box5375_9_gram10_left

private def box5375_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram10_left 0 0 10 11 (-63433457972247) false).map Grid.toRows)
private def box5375_9_gram11_left : Option (Grid 12) := box5375_9_gram11_leftRows.map Grid.ofRows
private theorem box5375_9_gram11_left_eq : splitChild? row5375Orientation.signs box5375_9_gram10_left 0 0 10 11 (-63433457972247) false = box5375_9_gram11_left := by decide +kernel

private def box5375_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram10_left 0 0 10 11 (-63433457972247) true).map Grid.toRows)
private def box5375_9_gram11_right : Option (Grid 12) := box5375_9_gram11_rightRows.map Grid.ofRows
private theorem box5375_9_gram11_right_eq : splitChild? row5375Orientation.signs box5375_9_gram10_left 0 0 10 11 (-63433457972247) true = box5375_9_gram11_right := by decide +kernel

private def box5375_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram11_left.bind (run row5375Orientation.signs 8 0xa15471535130a6b882b5a6855162506265b8b5a883b7b5a7a4b9b7a8b4a8))).map Grid.toRows)
private def box5375_9_gram12_run0 : Option (Grid 12) := box5375_9_gram12_run0Rows.map Grid.ofRows
private theorem box5375_9_gram12_run0_eq : (box5375_9_gram11_left.bind (run row5375Orientation.signs 8 0xa15471535130a6b882b5a6855162506265b8b5a883b7b5a7a4b9b7a8b4a8)) = box5375_9_gram12_run0 := by decide +kernel

private def box5375_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram12_run0.bind (run row5375Orientation.signs 7 0xa15471535130a6b882b5a6855162))).map Grid.toRows)
private def box5375_9_gram12_run8 : Option (Grid 12) := box5375_9_gram12_run8Rows.map Grid.ofRows
private theorem box5375_9_gram12_run8_eq : (box5375_9_gram12_run0.bind (run row5375Orientation.signs 7 0xa15471535130a6b882b5a6855162)) = box5375_9_gram12_run8 := by decide +kernel

private theorem box5375_9_gram12_run : box5375_9_gram11_left.bind (run row5375Orientation.signs 15 0xa15471535130a6b882b5a6855162506265b8b5a883b7b5a7a4b9b7a8b4a8) = box5375_9_gram12_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0xa15471535130a6b882b5a6855162506265b8b5a883b7b5a7a4b9b7a8b4a8 box5375_9_gram12_run0_eq (box5375_9_gram12_run8_eq)

private def box5375_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram12_run8 0 0 6 8 (-92379220116637) false).map Grid.toRows)
private def box5375_9_gram12_left : Option (Grid 12) := box5375_9_gram12_leftRows.map Grid.ofRows
private theorem box5375_9_gram12_left_eq : splitChild? row5375Orientation.signs box5375_9_gram12_run8 0 0 6 8 (-92379220116637) false = box5375_9_gram12_left := by decide +kernel

private def box5375_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram12_run8 0 0 6 8 (-92379220116637) true).map Grid.toRows)
private def box5375_9_gram12_right : Option (Grid 12) := box5375_9_gram12_rightRows.map Grid.ofRows
private theorem box5375_9_gram12_right_eq : splitChild? row5375Orientation.signs box5375_9_gram12_run8 0 0 6 8 (-92379220116637) true = box5375_9_gram12_right := by decide +kernel

private def box5375_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram12_left.bind (run row5375Orientation.signs 8 0x40b880767685b0758075407580625062b052605265b865a8a687b286))).map Grid.toRows)
private def box5375_9_gram13_run0 : Option (Grid 12) := box5375_9_gram13_run0Rows.map Grid.ofRows
private theorem box5375_9_gram13_run0_eq : (box5375_9_gram12_left.bind (run row5375Orientation.signs 8 0x40b880767685b0758075407580625062b052605265b865a8a687b286)) = box5375_9_gram13_run0 := by decide +kernel

private def box5375_9_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram13_run0.bind (run row5375Orientation.signs 6 0x40b880767685b07580754075))).map Grid.toRows)
private def box5375_9_gram13_run8 : Option (Grid 12) := box5375_9_gram13_run8Rows.map Grid.ofRows
private theorem box5375_9_gram13_run8_eq : (box5375_9_gram13_run0.bind (run row5375Orientation.signs 6 0x40b880767685b07580754075)) = box5375_9_gram13_run8 := by decide +kernel

private theorem box5375_9_gram13_run : box5375_9_gram12_left.bind (run row5375Orientation.signs 14 0x40b880767685b0758075407580625062b052605265b865a8a687b286) = box5375_9_gram13_run8 :=
  run_from_eq row5375Orientation.signs 8 6 0x40b880767685b0758075407580625062b052605265b865a8a687b286 box5375_9_gram13_run0_eq (box5375_9_gram13_run8_eq)

def box5375_9_gram13 : Tree 12 := .close 14 0x40b880767685b0758075407580625062b052605265b865a8a687b286
private theorem box5375_9_gram13_checked : box5375_9_gram13.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram13_run (by decide +kernel)

private def box5375_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram12_right.bind (run row5375Orientation.signs 8 0x4031431040b840b5b0758031837081a6b0858075a1738062a3b7b3768265a6b865b876a8))).map Grid.toRows)
private def box5375_9_gram14_run0 : Option (Grid 12) := box5375_9_gram14_run0Rows.map Grid.ofRows
private theorem box5375_9_gram14_run0_eq : (box5375_9_gram12_right.bind (run row5375Orientation.signs 8 0x4031431040b840b5b0758031837081a6b0858075a1738062a3b7b3768265a6b865b876a8)) = box5375_9_gram14_run0 := by decide +kernel

private def box5375_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram14_run0.bind (run row5375Orientation.signs 8 0x4031431040b840b5b0758031837081a6b0858075))).map Grid.toRows)
private def box5375_9_gram14_run8 : Option (Grid 12) := box5375_9_gram14_run8Rows.map Grid.ofRows
private theorem box5375_9_gram14_run8_eq : (box5375_9_gram14_run0.bind (run row5375Orientation.signs 8 0x4031431040b840b5b0758031837081a6b0858075)) = box5375_9_gram14_run8 := by decide +kernel

private def box5375_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram14_run8.bind (run row5375Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box5375_9_gram14_run16 : Option (Grid 12) := box5375_9_gram14_run16Rows.map Grid.ofRows
private theorem box5375_9_gram14_run16_eq : (box5375_9_gram14_run8.bind (run row5375Orientation.signs 2 0x40314310)) = box5375_9_gram14_run16 := by decide +kernel

private theorem box5375_9_gram14_run : box5375_9_gram12_right.bind (run row5375Orientation.signs 18 0x4031431040b840b5b0758031837081a6b0858075a1738062a3b7b3768265a6b865b876a8) = box5375_9_gram14_run16 :=
  run_from_eq row5375Orientation.signs 8 10 0x4031431040b840b5b0758031837081a6b0858075a1738062a3b7b3768265a6b865b876a8 box5375_9_gram14_run0_eq (run_from_eq row5375Orientation.signs 8 2 0x4031431040b840b5b0758031837081a6b0858075 box5375_9_gram14_run8_eq (box5375_9_gram14_run16_eq))

def box5375_9_gram14 : Tree 12 := .close 18 0x4031431040b840b5b0758031837081a6b0858075a1738062a3b7b3768265a6b865b876a8
private theorem box5375_9_gram14_checked : box5375_9_gram14.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram14_run (by decide +kernel)

def box5375_9_gram12 : Tree 12 := .split 15 0xa15471535130a6b882b5a6855162506265b8b5a883b7b5a7a4b9b7a8b4a8 6 8 (-92379220116637) box5375_9_gram13 box5375_9_gram14
private theorem box5375_9_gram12_checked : box5375_9_gram12.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box5375_9_gram12_run box5375_9_gram12_left_eq box5375_9_gram12_right_eq box5375_9_gram13_checked box5375_9_gram14_checked

private def box5375_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7))).map Grid.toRows)
private def box5375_9_gram15_run0 : Option (Grid 12) := box5375_9_gram15_run0Rows.map Grid.ofRows
private theorem box5375_9_gram15_run0_eq : (box5375_9_gram11_right.bind (run row5375Orientation.signs 8 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7)) = box5375_9_gram15_run0 := by decide +kernel

private def box5375_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310))).map Grid.toRows)
private def box5375_9_gram15_run8 : Option (Grid 12) := box5375_9_gram15_run8Rows.map Grid.ofRows
private theorem box5375_9_gram15_run8_eq : (box5375_9_gram15_run0.bind (run row5375Orientation.signs 5 0x40314370745043504310)) = box5375_9_gram15_run8 := by decide +kernel

private theorem box5375_9_gram15_run : box5375_9_gram11_right.bind (run row5375Orientation.signs 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7) = box5375_9_gram15_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7 box5375_9_gram15_run0_eq (box5375_9_gram15_run8_eq)

def box5375_9_gram15 : Tree 12 := .close 13 0x4031437074504350431054b8b49540755062605265b8b5a8b5a7
private theorem box5375_9_gram15_checked : box5375_9_gram15.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram15_run (by decide +kernel)

def box5375_9_gram11 : Tree 12 := .split 0 0x0 10 11 (-63433457972247) box5375_9_gram12 box5375_9_gram15
private theorem box5375_9_gram11_checked : box5375_9_gram11.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box5375_9_gram11_run box5375_9_gram11_left_eq box5375_9_gram11_right_eq box5375_9_gram12_checked box5375_9_gram15_checked

private theorem box5375_9_gram16_run : box5375_9_gram10_right.bind (run row5375Orientation.signs 0 0x0) = box5375_9_gram10_right :=
  run_from_zero row5375Orientation.signs 0 box5375_9_gram10_right

private def box5375_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram10_right 0 0 10 11 (-63433457972247) false).map Grid.toRows)
private def box5375_9_gram16_left : Option (Grid 12) := box5375_9_gram16_leftRows.map Grid.ofRows
private theorem box5375_9_gram16_left_eq : splitChild? row5375Orientation.signs box5375_9_gram10_right 0 0 10 11 (-63433457972247) false = box5375_9_gram16_left := by decide +kernel

private def box5375_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram10_right 0 0 10 11 (-63433457972247) true).map Grid.toRows)
private def box5375_9_gram16_right : Option (Grid 12) := box5375_9_gram16_rightRows.map Grid.ofRows
private theorem box5375_9_gram16_right_eq : splitChild? row5375Orientation.signs box5375_9_gram10_right 0 0 10 11 (-63433457972247) true = box5375_9_gram16_right := by decide +kernel

private def box5375_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram16_left.bind (run row5375Orientation.signs 8 0x76b3b376b5a8a3b783b7b5a7826598baa4b965b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_9_gram17_run0 : Option (Grid 12) := box5375_9_gram17_run0Rows.map Grid.ofRows
private theorem box5375_9_gram17_run0_eq : (box5375_9_gram16_left.bind (run row5375Orientation.signs 8 0x76b3b376b5a8a3b783b7b5a7826598baa4b965b8b7a8b5a8b4a8)) = box5375_9_gram17_run0 := by decide +kernel

private def box5375_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram17_run0.bind (run row5375Orientation.signs 5 0x76b3b376b5a8a3b783b7))).map Grid.toRows)
private def box5375_9_gram17_run8 : Option (Grid 12) := box5375_9_gram17_run8Rows.map Grid.ofRows
private theorem box5375_9_gram17_run8_eq : (box5375_9_gram17_run0.bind (run row5375Orientation.signs 5 0x76b3b376b5a8a3b783b7)) = box5375_9_gram17_run8 := by decide +kernel

private theorem box5375_9_gram17_run : box5375_9_gram16_left.bind (run row5375Orientation.signs 13 0x76b3b376b5a8a3b783b7b5a7826598baa4b965b8b7a8b5a8b4a8) = box5375_9_gram17_run8 :=
  run_from_eq row5375Orientation.signs 8 5 0x76b3b376b5a8a3b783b7b5a7826598baa4b965b8b7a8b5a8b4a8 box5375_9_gram17_run0_eq (box5375_9_gram17_run8_eq)

private def box5375_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram17_run8 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box5375_9_gram17_left : Option (Grid 12) := box5375_9_gram17_leftRows.map Grid.ofRows
private theorem box5375_9_gram17_left_eq : splitChild? row5375Orientation.signs box5375_9_gram17_run8 0 0 6 8 (-46338011280155) false = box5375_9_gram17_left := by decide +kernel

private def box5375_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram17_run8 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box5375_9_gram17_right : Option (Grid 12) := box5375_9_gram17_rightRows.map Grid.ofRows
private theorem box5375_9_gram17_right_eq : splitChild? row5375Orientation.signs box5375_9_gram17_run8 0 0 6 8 (-46338011280155) true = box5375_9_gram17_right := by decide +kernel

private def box5375_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram17_left.bind (run row5375Orientation.signs 8 0x512050b7b072b0628261b286a68581628261))).map Grid.toRows)
private def box5375_9_gram18_run0 : Option (Grid 12) := box5375_9_gram18_run0Rows.map Grid.ofRows
private theorem box5375_9_gram18_run0_eq : (box5375_9_gram17_left.bind (run row5375Orientation.signs 8 0x512050b7b072b0628261b286a68581628261)) = box5375_9_gram18_run0 := by decide +kernel

private def box5375_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram18_run0.bind (run row5375Orientation.signs 1 0x5120))).map Grid.toRows)
private def box5375_9_gram18_run8 : Option (Grid 12) := box5375_9_gram18_run8Rows.map Grid.ofRows
private theorem box5375_9_gram18_run8_eq : (box5375_9_gram18_run0.bind (run row5375Orientation.signs 1 0x5120)) = box5375_9_gram18_run8 := by decide +kernel

private theorem box5375_9_gram18_run : box5375_9_gram17_left.bind (run row5375Orientation.signs 9 0x512050b7b072b0628261b286a68581628261) = box5375_9_gram18_run8 :=
  run_from_eq row5375Orientation.signs 8 1 0x512050b7b072b0628261b286a68581628261 box5375_9_gram18_run0_eq (box5375_9_gram18_run8_eq)

private def box5375_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram18_run8 0 0 10 11 (-83491483527414) false).map Grid.toRows)
private def box5375_9_gram18_left : Option (Grid 12) := box5375_9_gram18_leftRows.map Grid.ofRows
private theorem box5375_9_gram18_left_eq : splitChild? row5375Orientation.signs box5375_9_gram18_run8 0 0 10 11 (-83491483527414) false = box5375_9_gram18_left := by decide +kernel

private def box5375_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram18_run8 0 0 10 11 (-83491483527414) true).map Grid.toRows)
private def box5375_9_gram18_right : Option (Grid 12) := box5375_9_gram18_rightRows.map Grid.ofRows
private theorem box5375_9_gram18_right_eq : splitChild? row5375Orientation.signs box5375_9_gram18_run8 0 0 10 11 (-83491483527414) true = box5375_9_gram18_right := by decide +kernel

private def box5375_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram18_left.bind (run row5375Orientation.signs 8 0x918691848174816298ba74a898b796b782b574a597baa4b9b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_9_gram19_run0 : Option (Grid 12) := box5375_9_gram19_run0Rows.map Grid.ofRows
private theorem box5375_9_gram19_run0_eq : (box5375_9_gram18_left.bind (run row5375Orientation.signs 8 0x918691848174816298ba74a898b796b782b574a597baa4b9b7a8b5a8b4a8)) = box5375_9_gram19_run0 := by decide +kernel

private def box5375_9_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram19_run0.bind (run row5375Orientation.signs 7 0x918691848174816298ba74a898b7))).map Grid.toRows)
private def box5375_9_gram19_run8 : Option (Grid 12) := box5375_9_gram19_run8Rows.map Grid.ofRows
private theorem box5375_9_gram19_run8_eq : (box5375_9_gram19_run0.bind (run row5375Orientation.signs 7 0x918691848174816298ba74a898b7)) = box5375_9_gram19_run8 := by decide +kernel

private theorem box5375_9_gram19_run : box5375_9_gram18_left.bind (run row5375Orientation.signs 15 0x918691848174816298ba74a898b796b782b574a597baa4b9b7a8b5a8b4a8) = box5375_9_gram19_run8 :=
  run_from_eq row5375Orientation.signs 8 7 0x918691848174816298ba74a898b796b782b574a597baa4b9b7a8b5a8b4a8 box5375_9_gram19_run0_eq (box5375_9_gram19_run8_eq)

def box5375_9_gram19 : Tree 12 := .close 15 0x918691848174816298ba74a898b796b782b574a597baa4b9b7a8b5a8b4a8
private theorem box5375_9_gram19_checked : box5375_9_gram19.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram19_run (by decide +kernel)

private def box5375_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram18_right.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a1545163506297baa6b865b864b854b8b7a8b5a8b4a8))).map Grid.toRows)
private def box5375_9_gram20_run0 : Option (Grid 12) := box5375_9_gram20_run0Rows.map Grid.ofRows
private theorem box5375_9_gram20_run0_eq : (box5375_9_gram18_right.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a1545163506297baa6b865b864b854b8b7a8b5a8b4a8)) = box5375_9_gram20_run0 := by decide +kernel

private def box5375_9_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram20_run0.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a15451635062))).map Grid.toRows)
private def box5375_9_gram20_run8 : Option (Grid 12) := box5375_9_gram20_run8Rows.map Grid.ofRows
private theorem box5375_9_gram20_run8_eq : (box5375_9_gram20_run0.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a15451635062)) = box5375_9_gram20_run8 := by decide +kernel

private def box5375_9_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram20_run8.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7))).map Grid.toRows)
private def box5375_9_gram20_run16 : Option (Grid 12) := box5375_9_gram20_run16Rows.map Grid.ofRows
private theorem box5375_9_gram20_run16_eq : (box5375_9_gram20_run8.bind (run row5375Orientation.signs 8 0xa164a15464735162a6416431a120431074b976a8a0b7)) = box5375_9_gram20_run16 := by decide +kernel

private def box5375_9_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram20_run16.bind (run row5375Orientation.signs 3 0xa164a1546473))).map Grid.toRows)
private def box5375_9_gram20_run24 : Option (Grid 12) := box5375_9_gram20_run24Rows.map Grid.ofRows
private theorem box5375_9_gram20_run24_eq : (box5375_9_gram20_run16.bind (run row5375Orientation.signs 3 0xa164a1546473)) = box5375_9_gram20_run24 := by decide +kernel

private theorem box5375_9_gram20_run : box5375_9_gram18_right.bind (run row5375Orientation.signs 27 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a1545163506297baa6b865b864b854b8b7a8b5a8b4a8) = box5375_9_gram20_run24 :=
  run_from_eq row5375Orientation.signs 8 19 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a1545163506297baa6b865b864b854b8b7a8b5a8b4a8 box5375_9_gram20_run0_eq (run_from_eq row5375Orientation.signs 8 11 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a15451635062 box5375_9_gram20_run8_eq (run_from_eq row5375Orientation.signs 8 3 0xa164a15464735162a6416431a120431074b976a8a0b7 box5375_9_gram20_run16_eq (box5375_9_gram20_run24_eq)))

def box5375_9_gram20 : Tree 12 := .close 27 0xa164a15464735162a6416431a120431074b976a8a0b7a0b540b5a285b0758265a1545163506297baa6b865b864b854b8b7a8b5a8b4a8
private theorem box5375_9_gram20_checked : box5375_9_gram20.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram20_run (by decide +kernel)

def box5375_9_gram18 : Tree 12 := .split 9 0x512050b7b072b0628261b286a68581628261 10 11 (-83491483527414) box5375_9_gram19 box5375_9_gram20
private theorem box5375_9_gram18_checked : box5375_9_gram18.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box5375_9_gram18_run box5375_9_gram18_left_eq box5375_9_gram18_right_eq box5375_9_gram19_checked box5375_9_gram20_checked

private def box5375_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram17_right.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385836582658162a6b865b864b8a6858265))).map Grid.toRows)
private def box5375_9_gram21_run0 : Option (Grid 12) := box5375_9_gram21_run0Rows.map Grid.ofRows
private theorem box5375_9_gram21_run0_eq : (box5375_9_gram17_right.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385836582658162a6b865b864b8a6858265)) = box5375_9_gram21_run0 := by decide +kernel

private def box5375_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run0.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385))).map Grid.toRows)
private def box5375_9_gram21_run8 : Option (Grid 12) := box5375_9_gram21_run8Rows.map Grid.ofRows
private theorem box5375_9_gram21_run8_eq : (box5375_9_gram21_run0.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385)) = box5375_9_gram21_run8 := by decide +kernel

private def box5375_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run8.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a17381628261))).map Grid.toRows)
private def box5375_9_gram21_run16 : Option (Grid 12) := box5375_9_gram21_run16Rows.map Grid.ofRows
private theorem box5375_9_gram21_run16_eq : (box5375_9_gram21_run8.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a17381628261)) = box5375_9_gram21_run16 := by decide +kernel

private def box5375_9_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run16.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7))).map Grid.toRows)
private def box5375_9_gram21_run24 : Option (Grid 12) := box5375_9_gram21_run24Rows.map Grid.ofRows
private theorem box5375_9_gram21_run24_eq : (box5375_9_gram21_run16.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7)) = box5375_9_gram21_run24 := by decide +kernel

private def box5375_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run24.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b286))).map Grid.toRows)
private def box5375_9_gram21_run32 : Option (Grid 12) := box5375_9_gram21_run32Rows.map Grid.ofRows
private theorem box5375_9_gram21_run32_eq : (box5375_9_gram21_run24.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b286)) = box5375_9_gram21_run32 := by decide +kernel

private def box5375_9_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run32.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba))).map Grid.toRows)
private def box5375_9_gram21_run40 : Option (Grid 12) := box5375_9_gram21_run40Rows.map Grid.ofRows
private theorem box5375_9_gram21_run40_eq : (box5375_9_gram21_run32.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba)) = box5375_9_gram21_run40 := by decide +kernel

private def box5375_9_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run40.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6))).map Grid.toRows)
private def box5375_9_gram21_run48 : Option (Grid 12) := box5375_9_gram21_run48Rows.map Grid.ofRows
private theorem box5375_9_gram21_run48_eq : (box5375_9_gram21_run40.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6)) = box5375_9_gram21_run48 := by decide +kernel

private def box5375_9_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run48.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a45364514351652121303210))).map Grid.toRows)
private def box5375_9_gram21_run56 : Option (Grid 12) := box5375_9_gram21_run56Rows.map Grid.ofRows
private theorem box5375_9_gram21_run56_eq : (box5375_9_gram21_run48.bind (run row5375Orientation.signs 8 0xa98686a4a68496849864a45364514351652121303210)) = box5375_9_gram21_run56 := by decide +kernel

private def box5375_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram21_run56.bind (run row5375Orientation.signs 3 0xa98686a4a684))).map Grid.toRows)
private def box5375_9_gram21_run64 : Option (Grid 12) := box5375_9_gram21_run64Rows.map Grid.ofRows
private theorem box5375_9_gram21_run64_eq : (box5375_9_gram21_run56.bind (run row5375Orientation.signs 3 0xa98686a4a684)) = box5375_9_gram21_run64 := by decide +kernel

private theorem box5375_9_gram21_run : box5375_9_gram17_right.bind (run row5375Orientation.signs 67 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385836582658162a6b865b864b8a6858265) = box5375_9_gram21_run64 :=
  run_from_eq row5375Orientation.signs 8 59 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385836582658162a6b865b864b8a6858265 box5375_9_gram21_run0_eq (run_from_eq row5375Orientation.signs 8 51 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385 box5375_9_gram21_run8_eq (run_from_eq row5375Orientation.signs 8 43 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a17381628261 box5375_9_gram21_run16_eq (run_from_eq row5375Orientation.signs 8 35 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7 box5375_9_gram21_run24_eq (run_from_eq row5375Orientation.signs 8 27 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b286 box5375_9_gram21_run32_eq (run_from_eq row5375Orientation.signs 8 19 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba box5375_9_gram21_run40_eq (run_from_eq row5375Orientation.signs 8 11 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6 box5375_9_gram21_run48_eq (run_from_eq row5375Orientation.signs 8 3 0xa98686a4a68496849864a45364514351652121303210 box5375_9_gram21_run56_eq (box5375_9_gram21_run64_eq))))))))

def box5375_9_gram21 : Tree 12 := .close 67 0xa98686a4a68496849864a4536451435165212130321096ba96b732b7a687a387538798b683a6b37676b36452514242512130321096ba42b876a896b732b7a687a38783a6b2865186b37651a476b38261213076a832b7a687b286a186b37676b3a1738162826176a883a7a687a387b37664b57685a385836582658162a6b865b864b8a6858265
private theorem box5375_9_gram21_checked : box5375_9_gram21.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram21_run (by decide +kernel)

def box5375_9_gram17 : Tree 12 := .split 13 0x76b3b376b5a8a3b783b7b5a7826598baa4b965b8b7a8b5a8b4a8 6 8 (-46338011280155) box5375_9_gram18 box5375_9_gram21
private theorem box5375_9_gram17_checked : box5375_9_gram17.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box5375_9_gram17_run box5375_9_gram17_left_eq box5375_9_gram17_right_eq box5375_9_gram18_checked box5375_9_gram21_checked

private def box5375_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram16_right.bind (run row5375Orientation.signs 8 0x71b0b072b162b062b2858261b184816282b5b495b5a8b5a7))).map Grid.toRows)
private def box5375_9_gram22_run0 : Option (Grid 12) := box5375_9_gram22_run0Rows.map Grid.ofRows
private theorem box5375_9_gram22_run0_eq : (box5375_9_gram16_right.bind (run row5375Orientation.signs 8 0x71b0b072b162b062b2858261b184816282b5b495b5a8b5a7)) = box5375_9_gram22_run0 := by decide +kernel

private def box5375_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram22_run0.bind (run row5375Orientation.signs 4 0x71b0b072b162b062))).map Grid.toRows)
private def box5375_9_gram22_run8 : Option (Grid 12) := box5375_9_gram22_run8Rows.map Grid.ofRows
private theorem box5375_9_gram22_run8_eq : (box5375_9_gram22_run0.bind (run row5375Orientation.signs 4 0x71b0b072b162b062)) = box5375_9_gram22_run8 := by decide +kernel

private theorem box5375_9_gram22_run : box5375_9_gram16_right.bind (run row5375Orientation.signs 12 0x71b0b072b162b062b2858261b184816282b5b495b5a8b5a7) = box5375_9_gram22_run8 :=
  run_from_eq row5375Orientation.signs 8 4 0x71b0b072b162b062b2858261b184816282b5b495b5a8b5a7 box5375_9_gram22_run0_eq (box5375_9_gram22_run8_eq)

private def box5375_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram22_run8 0 0 6 8 (-46338011280155) false).map Grid.toRows)
private def box5375_9_gram22_left : Option (Grid 12) := box5375_9_gram22_leftRows.map Grid.ofRows
private theorem box5375_9_gram22_left_eq : splitChild? row5375Orientation.signs box5375_9_gram22_run8 0 0 6 8 (-46338011280155) false = box5375_9_gram22_left := by decide +kernel

private def box5375_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5375Orientation.signs box5375_9_gram22_run8 0 0 6 8 (-46338011280155) true).map Grid.toRows)
private def box5375_9_gram22_right : Option (Grid 12) := box5375_9_gram22_rightRows.map Grid.ofRows
private theorem box5375_9_gram22_right_eq : splitChild? row5375Orientation.signs box5375_9_gram22_run8 0 0 6 8 (-46338011280155) true = box5375_9_gram22_right := by decide +kernel

private def box5375_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261))).map Grid.toRows)
private def box5375_9_gram23_run0 : Option (Grid 12) := box5375_9_gram23_run0Rows.map Grid.ofRows
private theorem box5375_9_gram23_run0_eq : (box5375_9_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261)) = box5375_9_gram23_run0 := by decide +kernel

private theorem box5375_9_gram23_run : box5375_9_gram22_left.bind (run row5375Orientation.signs 5 0x312021b6b286b2858261) = box5375_9_gram23_run0 :=
  box5375_9_gram23_run0_eq

def box5375_9_gram23 : Tree 12 := .close 5 0x312021b6b286b2858261
private theorem box5375_9_gram23_checked : box5375_9_gram23.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box5375_9_gram23_run (by decide +kernel)

private def box5375_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5375_9_gram22_right.bind (run row5375Orientation.signs 7 0x71322130321021b6b28572858261))).map Grid.toRows)
private def box5375_9_gram24_run0 : Option (Grid 12) := box5375_9_gram24_run0Rows.map Grid.ofRows
private theorem box5375_9_gram24_run0_eq : (box5375_9_gram22_right.bind (run row5375Orientation.signs 7 0x71322130321021b6b28572858261)) = box5375_9_gram24_run0 := by decide +kernel

private theorem box5375_9_gram24_run : box5375_9_gram22_right.bind (run row5375Orientation.signs 7 0x71322130321021b6b28572858261) = box5375_9_gram24_run0 :=
  box5375_9_gram24_run0_eq

def box5375_9_gram24 : Tree 12 := .close 7 0x71322130321021b6b28572858261
private theorem box5375_9_gram24_checked : box5375_9_gram24.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box5375_9_gram24_run (by decide +kernel)

def box5375_9_gram22 : Tree 12 := .split 12 0x71b0b072b162b062b2858261b184816282b5b495b5a8b5a7 6 8 (-46338011280155) box5375_9_gram23 box5375_9_gram24
private theorem box5375_9_gram22_checked : box5375_9_gram22.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram22_run box5375_9_gram22_left_eq box5375_9_gram22_right_eq box5375_9_gram23_checked box5375_9_gram24_checked

def box5375_9_gram16 : Tree 12 := .split 0 0x0 10 11 (-63433457972247) box5375_9_gram17 box5375_9_gram22
private theorem box5375_9_gram16_checked : box5375_9_gram16.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram16_run box5375_9_gram16_left_eq box5375_9_gram16_right_eq box5375_9_gram17_checked box5375_9_gram22_checked

def box5375_9_gram10 : Tree 12 := .split 0 0x0 6 8 (-69358615698396) box5375_9_gram11 box5375_9_gram16
private theorem box5375_9_gram10_checked : box5375_9_gram10.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram10_run box5375_9_gram10_left_eq box5375_9_gram10_right_eq box5375_9_gram11_checked box5375_9_gram16_checked

def box5375_9_gram8 : Tree 12 := .split 19 0x6032321021303261321021303210326121303210326121303210326121303210326121303210 10 11 (-103549509082580) box5375_9_gram9 box5375_9_gram10
private theorem box5375_9_gram8_checked : box5375_9_gram8.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5375_9_gram8_run box5375_9_gram8_left_eq box5375_9_gram8_right_eq box5375_9_gram9_checked box5375_9_gram10_checked

def box5375_9_gram0 : Tree 12 := .split 10 0x32617163213074a8ba8776b3b073516365724031 6 8 (-115399824534878) box5375_9_gram1 box5375_9_gram8
private theorem box5375_9_gram0_checked : box5375_9_gram0.checkToFrom row5375Orientation.signs (fun _ => false) box5375_9_start = true :=
  Tree.checkToFrom_split_eq box5375_9_gram0_run box5375_9_gram0_left_eq box5375_9_gram0_right_eq box5375_9_gram1_checked box5375_9_gram8_checked

def box5375_9 : CoherenceTree 12 := .box box5375_9_gram0

theorem box5375_9_checked : box5375_9.withAngles row5375Pattern row5375Orientation.signs row5375Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5375Pattern) (s := row5375Orientation.signs) (cuts := row5375Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5375_9_gram0)
    box5375_9_start_eq box5375_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
