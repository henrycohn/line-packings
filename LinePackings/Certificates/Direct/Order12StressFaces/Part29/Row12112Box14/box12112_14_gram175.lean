module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram174_left.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_14_gram175_run0 : Option (Grid 12) := box12112_14_gram175_run0Rows.map Grid.ofRows
private theorem box12112_14_gram175_run0_eq : (box12112_14_gram174_left.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_14_gram175_run0 := by decide +kernel

private theorem box12112_14_gram175_run : box12112_14_gram174_left.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_14_gram175_run0 :=
  box12112_14_gram175_run0_eq

private def box12112_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram175_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram175_left : Option (Grid 12) := box12112_14_gram175_leftRows.map Grid.ofRows
private theorem box12112_14_gram175_left_eq : splitChild? row12112Orientation.signs box12112_14_gram175_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram175_left := by decide +kernel

private def box12112_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram175_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram175_right : Option (Grid 12) := box12112_14_gram175_rightRows.map Grid.ofRows
private theorem box12112_14_gram175_right_eq : splitChild? row12112Orientation.signs box12112_14_gram175_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram175_right := by decide +kernel

private theorem box12112_14_gram176_run : box12112_14_gram175_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram175_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram175_left

private def box12112_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram175_left 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram176_left : Option (Grid 12) := box12112_14_gram176_leftRows.map Grid.ofRows
private theorem box12112_14_gram176_left_eq : splitChild? row12112Orientation.signs box12112_14_gram175_left 0 0 2 3 (35287065292926) false = box12112_14_gram176_left := by decide +kernel

private def box12112_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram175_left 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram176_right : Option (Grid 12) := box12112_14_gram176_rightRows.map Grid.ofRows
private theorem box12112_14_gram176_right_eq : splitChild? row12112Orientation.signs box12112_14_gram175_left 0 0 2 3 (35287065292926) true = box12112_14_gram176_right := by decide +kernel

private def box12112_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram176_left.bind (run row12112Orientation.signs 5 0x42108652653250322130))).map Grid.toRows)
private def box12112_14_gram177_run0 : Option (Grid 12) := box12112_14_gram177_run0Rows.map Grid.ofRows
private theorem box12112_14_gram177_run0_eq : (box12112_14_gram176_left.bind (run row12112Orientation.signs 5 0x42108652653250322130)) = box12112_14_gram177_run0 := by decide +kernel

private theorem box12112_14_gram177_run : box12112_14_gram176_left.bind (run row12112Orientation.signs 5 0x42108652653250322130) = box12112_14_gram177_run0 :=
  box12112_14_gram177_run0_eq

private def box12112_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram177_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram177_left : Option (Grid 12) := box12112_14_gram177_leftRows.map Grid.ofRows
private theorem box12112_14_gram177_left_eq : splitChild? row12112Orientation.signs box12112_14_gram177_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram177_left := by decide +kernel

private def box12112_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram177_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram177_right : Option (Grid 12) := box12112_14_gram177_rightRows.map Grid.ofRows
private theorem box12112_14_gram177_right_eq : splitChild? row12112Orientation.signs box12112_14_gram177_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram177_right := by decide +kernel

private def box12112_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram177_left.bind (run row12112Orientation.signs 3 0x726376836132))).map Grid.toRows)
private def box12112_14_gram178_run0 : Option (Grid 12) := box12112_14_gram178_run0Rows.map Grid.ofRows
private theorem box12112_14_gram178_run0_eq : (box12112_14_gram177_left.bind (run row12112Orientation.signs 3 0x726376836132)) = box12112_14_gram178_run0 := by decide +kernel

private theorem box12112_14_gram178_run : box12112_14_gram177_left.bind (run row12112Orientation.signs 3 0x726376836132) = box12112_14_gram178_run0 :=
  box12112_14_gram178_run0_eq

private def box12112_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram178_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram178_left : Option (Grid 12) := box12112_14_gram178_leftRows.map Grid.ofRows
private theorem box12112_14_gram178_left_eq : splitChild? row12112Orientation.signs box12112_14_gram178_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram178_left := by decide +kernel

private def box12112_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram178_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram178_right : Option (Grid 12) := box12112_14_gram178_rightRows.map Grid.ofRows
private theorem box12112_14_gram178_right_eq : splitChild? row12112Orientation.signs box12112_14_gram178_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram178_right := by decide +kernel

private def box12112_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram178_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b165b263b376768372838632))).map Grid.toRows)
private def box12112_14_gram179_run0 : Option (Grid 12) := box12112_14_gram179_run0Rows.map Grid.ofRows
private theorem box12112_14_gram179_run0_eq : (box12112_14_gram178_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b165b263b376768372838632)) = box12112_14_gram179_run0 := by decide +kernel

private theorem box12112_14_gram179_run : box12112_14_gram178_left.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b165b263b376768372838632) = box12112_14_gram179_run0 :=
  box12112_14_gram179_run0_eq

private def box12112_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram179_run0 0 0 2 3 (28216833382853) false).map Grid.toRows)
private def box12112_14_gram179_left : Option (Grid 12) := box12112_14_gram179_leftRows.map Grid.ofRows
private theorem box12112_14_gram179_left_eq : splitChild? row12112Orientation.signs box12112_14_gram179_run0 0 0 2 3 (28216833382853) false = box12112_14_gram179_left := by decide +kernel

private def box12112_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram179_run0 0 0 2 3 (28216833382853) true).map Grid.toRows)
private def box12112_14_gram179_right : Option (Grid 12) := box12112_14_gram179_rightRows.map Grid.ofRows
private theorem box12112_14_gram179_right_eq : splitChild? row12112Orientation.signs box12112_14_gram179_run0 0 0 2 3 (28216833382853) true = box12112_14_gram179_right := by decide +kernel

private def box12112_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram179_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b563b372917275326532b13281327132513292867283b2638163538286322130))).map Grid.toRows)
private def box12112_14_gram180_run0 : Option (Grid 12) := box12112_14_gram180_run0Rows.map Grid.ofRows
private theorem box12112_14_gram180_run0_eq : (box12112_14_gram179_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b563b372917275326532b13281327132513292867283b2638163538286322130)) = box12112_14_gram180_run0 := by decide +kernel

private theorem box12112_14_gram180_run : box12112_14_gram179_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b563b372917275326532b13281327132513292867283b2638163538286322130) = box12112_14_gram180_run0 :=
  box12112_14_gram180_run0_eq

def box12112_14_gram180 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b563b372917275326532b13281327132513292867283b2638163538286322130
private theorem box12112_14_gram180_checked : box12112_14_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram180_run (by decide +kernel)

private def box12112_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram179_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130))).map Grid.toRows)
private def box12112_14_gram181_run0 : Option (Grid 12) := box12112_14_gram181_run0Rows.map Grid.ofRows
private theorem box12112_14_gram181_run0_eq : (box12112_14_gram179_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130)) = box12112_14_gram181_run0 := by decide +kernel

private theorem box12112_14_gram181_run : box12112_14_gram179_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362b532b1328132513292712130) = box12112_14_gram181_run0 :=
  box12112_14_gram181_run0_eq

def box12112_14_gram181 : Tree 12 := .close 10 0xb1a5a19491839362b532b1328132513292712130
private theorem box12112_14_gram181_checked : box12112_14_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram181_run (by decide +kernel)

def box12112_14_gram179 : Tree 12 := .split 13 0xb372b263b372b263b372b263b372b165b263b376768372838632 2 3 (28216833382853) box12112_14_gram180 box12112_14_gram181
private theorem box12112_14_gram179_checked : box12112_14_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram179_run box12112_14_gram179_left_eq box12112_14_gram179_right_eq box12112_14_gram180_checked box12112_14_gram181_checked

private def box12112_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram178_right.bind (run row12112Orientation.signs 32 0xb1a4b4324231431042a543b2b372a152b1324251405154baa2b8a8b5b832b532b432425154bab873b263b372b532b263b372b263b1635163b37265325132b2767683728353828632))).map Grid.toRows)
private def box12112_14_gram182_run0 : Option (Grid 12) := box12112_14_gram182_run0Rows.map Grid.ofRows
private theorem box12112_14_gram182_run0_eq : (box12112_14_gram178_right.bind (run row12112Orientation.signs 32 0xb1a4b4324231431042a543b2b372a152b1324251405154baa2b8a8b5b832b532b432425154bab873b263b372b532b263b372b263b1635163b37265325132b2767683728353828632)) = box12112_14_gram182_run0 := by decide +kernel

private def box12112_14_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram182_run0.bind (run row12112Orientation.signs 4 0xb1a4b43242314310))).map Grid.toRows)
private def box12112_14_gram182_run32 : Option (Grid 12) := box12112_14_gram182_run32Rows.map Grid.ofRows
private theorem box12112_14_gram182_run32_eq : (box12112_14_gram182_run0.bind (run row12112Orientation.signs 4 0xb1a4b43242314310)) = box12112_14_gram182_run32 := by decide +kernel

private theorem box12112_14_gram182_run : box12112_14_gram178_right.bind (run row12112Orientation.signs 36 0xb1a4b4324231431042a543b2b372a152b1324251405154baa2b8a8b5b832b532b432425154bab873b263b372b532b263b372b263b1635163b37265325132b2767683728353828632) = box12112_14_gram182_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4b4324231431042a543b2b372a152b1324251405154baa2b8a8b5b832b532b432425154bab873b263b372b532b263b372b263b1635163b37265325132b2767683728353828632 box12112_14_gram182_run0_eq (box12112_14_gram182_run32_eq)

def box12112_14_gram182 : Tree 12 := .close 36 0xb1a4b4324231431042a543b2b372a152b1324251405154baa2b8a8b5b832b532b432425154bab873b263b372b532b263b372b263b1635163b37265325132b2767683728353828632
private theorem box12112_14_gram182_checked : box12112_14_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram182_run (by decide +kernel)

def box12112_14_gram178 : Tree 12 := .split 3 0x726376836132 2 8 (-148617386513094) box12112_14_gram179 box12112_14_gram182
private theorem box12112_14_gram178_checked : box12112_14_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram178_run box12112_14_gram178_left_eq box12112_14_gram178_right_eq box12112_14_gram179_checked box12112_14_gram182_checked

private def box12112_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram177_right.bind (run row12112Orientation.signs 5 0x72637683865265326132))).map Grid.toRows)
private def box12112_14_gram183_run0 : Option (Grid 12) := box12112_14_gram183_run0Rows.map Grid.ofRows
private theorem box12112_14_gram183_run0_eq : (box12112_14_gram177_right.bind (run row12112Orientation.signs 5 0x72637683865265326132)) = box12112_14_gram183_run0 := by decide +kernel

private theorem box12112_14_gram183_run : box12112_14_gram177_right.bind (run row12112Orientation.signs 5 0x72637683865265326132) = box12112_14_gram183_run0 :=
  box12112_14_gram183_run0_eq

private def box12112_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram183_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram183_left : Option (Grid 12) := box12112_14_gram183_leftRows.map Grid.ofRows
private theorem box12112_14_gram183_left_eq : splitChild? row12112Orientation.signs box12112_14_gram183_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram183_left := by decide +kernel

private def box12112_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram183_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram183_right : Option (Grid 12) := box12112_14_gram183_rightRows.map Grid.ofRows
private theorem box12112_14_gram183_right_eq : splitChild? row12112Orientation.signs box12112_14_gram183_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram183_right := by decide +kernel

private def box12112_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram183_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b165b263b376768372838632))).map Grid.toRows)
private def box12112_14_gram184_run0 : Option (Grid 12) := box12112_14_gram184_run0Rows.map Grid.ofRows
private theorem box12112_14_gram184_run0_eq : (box12112_14_gram183_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b165b263b376768372838632)) = box12112_14_gram184_run0 := by decide +kernel

private theorem box12112_14_gram184_run : box12112_14_gram183_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b165b263b376768372838632) = box12112_14_gram184_run0 :=
  box12112_14_gram184_run0_eq

private def box12112_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram184_run0 0 0 2 3 (28216833382853) false).map Grid.toRows)
private def box12112_14_gram184_left : Option (Grid 12) := box12112_14_gram184_leftRows.map Grid.ofRows
private theorem box12112_14_gram184_left_eq : splitChild? row12112Orientation.signs box12112_14_gram184_run0 0 0 2 3 (28216833382853) false = box12112_14_gram184_left := by decide +kernel

private def box12112_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram184_run0 0 0 2 3 (28216833382853) true).map Grid.toRows)
private def box12112_14_gram184_right : Option (Grid 12) := box12112_14_gram184_rightRows.map Grid.ofRows
private theorem box12112_14_gram184_right_eq : splitChild? row12112Orientation.signs box12112_14_gram184_run0 0 0 2 3 (28216833382853) true = box12112_14_gram184_right := by decide +kernel

private def box12112_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram184_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251421054baa2b8a8b57283b873b563b263816351635382b372b832863265322130))).map Grid.toRows)
private def box12112_14_gram185_run0 : Option (Grid 12) := box12112_14_gram185_run0Rows.map Grid.ofRows
private theorem box12112_14_gram185_run0_eq : (box12112_14_gram184_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251421054baa2b8a8b57283b873b563b263816351635382b372b832863265322130)) = box12112_14_gram185_run0 := by decide +kernel

private def box12112_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram185_run0.bind (run row12112Orientation.signs 3 0x51baa1b8a187))).map Grid.toRows)
private def box12112_14_gram185_run32 : Option (Grid 12) := box12112_14_gram185_run32Rows.map Grid.ofRows
private theorem box12112_14_gram185_run32_eq : (box12112_14_gram185_run0.bind (run row12112Orientation.signs 3 0x51baa1b8a187)) = box12112_14_gram185_run32 := by decide +kernel

private theorem box12112_14_gram185_run : box12112_14_gram184_left.bind (run row12112Orientation.signs 35 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251421054baa2b8a8b57283b873b563b263816351635382b372b832863265322130) = box12112_14_gram185_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251421054baa2b8a8b57283b873b563b263816351635382b372b832863265322130 box12112_14_gram185_run0_eq (box12112_14_gram185_run32_eq)

def box12112_14_gram185 : Tree 12 := .close 35 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251421054baa2b8a8b57283b873b563b263816351635382b372b832863265322130
private theorem box12112_14_gram185_checked : box12112_14_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram185_run (by decide +kernel)

private def box12112_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram184_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_14_gram186_run0 : Option (Grid 12) := box12112_14_gram186_run0Rows.map Grid.ofRows
private theorem box12112_14_gram186_run0_eq : (box12112_14_gram184_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_14_gram186_run0 := by decide +kernel

private theorem box12112_14_gram186_run : box12112_14_gram184_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_14_gram186_run0 :=
  box12112_14_gram186_run0_eq

def box12112_14_gram186 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_14_gram186_checked : box12112_14_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram186_run (by decide +kernel)

def box12112_14_gram184 : Tree 12 := .split 10 0xb263b372b263b372b165b263b376768372838632 2 3 (28216833382853) box12112_14_gram185 box12112_14_gram186
private theorem box12112_14_gram184_checked : box12112_14_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram184_run box12112_14_gram184_left_eq box12112_14_gram184_right_eq box12112_14_gram185_checked box12112_14_gram186_checked

private def box12112_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram183_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a152b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b2767683728381638632))).map Grid.toRows)
private def box12112_14_gram187_run0 : Option (Grid 12) := box12112_14_gram187_run0Rows.map Grid.ofRows
private theorem box12112_14_gram187_run0_eq : (box12112_14_gram183_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a152b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b2767683728381638632)) = box12112_14_gram187_run0 := by decide +kernel

private theorem box12112_14_gram187_run : box12112_14_gram183_right.bind (run row12112Orientation.signs 24 0x51baa1b8b1a5a152b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b2767683728381638632) = box12112_14_gram187_run0 :=
  box12112_14_gram187_run0_eq

def box12112_14_gram187 : Tree 12 := .close 24 0x51baa1b8b1a5a152b532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b2767683728381638632
private theorem box12112_14_gram187_checked : box12112_14_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram187_run (by decide +kernel)

def box12112_14_gram183 : Tree 12 := .split 5 0x72637683865265326132 2 8 (-148617386513094) box12112_14_gram184 box12112_14_gram187
private theorem box12112_14_gram183_checked : box12112_14_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram183_run box12112_14_gram183_left_eq box12112_14_gram183_right_eq box12112_14_gram184_checked box12112_14_gram187_checked

def box12112_14_gram177 : Tree 12 := .split 5 0x42108652653250322130 3 6 (-20791561235030) box12112_14_gram178 box12112_14_gram183
private theorem box12112_14_gram177_checked : box12112_14_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram177_run box12112_14_gram177_left_eq box12112_14_gram177_right_eq box12112_14_gram178_checked box12112_14_gram183_checked

private def box12112_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram176_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652863251322130))).map Grid.toRows)
private def box12112_14_gram188_run0 : Option (Grid 12) := box12112_14_gram188_run0Rows.map Grid.ofRows
private theorem box12112_14_gram188_run0_eq : (box12112_14_gram176_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652863251322130)) = box12112_14_gram188_run0 := by decide +kernel

private theorem box12112_14_gram188_run : box12112_14_gram176_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652863251322130) = box12112_14_gram188_run0 :=
  box12112_14_gram188_run0_eq

private def box12112_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram188_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram188_left : Option (Grid 12) := box12112_14_gram188_leftRows.map Grid.ofRows
private theorem box12112_14_gram188_left_eq : splitChild? row12112Orientation.signs box12112_14_gram188_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram188_left := by decide +kernel

private def box12112_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram188_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram188_right : Option (Grid 12) := box12112_14_gram188_rightRows.map Grid.ofRows
private theorem box12112_14_gram188_right_eq : splitChild? row12112Orientation.signs box12112_14_gram188_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram188_right := by decide +kernel

private def box12112_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram188_left.bind (run row12112Orientation.signs 3 0xb16593626132))).map Grid.toRows)
private def box12112_14_gram189_run0 : Option (Grid 12) := box12112_14_gram189_run0Rows.map Grid.ofRows
private theorem box12112_14_gram189_run0_eq : (box12112_14_gram188_left.bind (run row12112Orientation.signs 3 0xb16593626132)) = box12112_14_gram189_run0 := by decide +kernel

private theorem box12112_14_gram189_run : box12112_14_gram188_left.bind (run row12112Orientation.signs 3 0xb16593626132) = box12112_14_gram189_run0 :=
  box12112_14_gram189_run0_eq

private def box12112_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram189_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram189_left : Option (Grid 12) := box12112_14_gram189_leftRows.map Grid.ofRows
private theorem box12112_14_gram189_left_eq : splitChild? row12112Orientation.signs box12112_14_gram189_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram189_left := by decide +kernel

private def box12112_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram189_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram189_right : Option (Grid 12) := box12112_14_gram189_rightRows.map Grid.ofRows
private theorem box12112_14_gram189_right_eq : splitChild? row12112Orientation.signs box12112_14_gram189_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram189_right := by decide +kernel

private def box12112_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram189_left.bind (run row12112Orientation.signs 22 0x9862863286919271326161988296819672859183816386929362753271329271928672857283918386328132))).map Grid.toRows)
private def box12112_14_gram190_run0 : Option (Grid 12) := box12112_14_gram190_run0Rows.map Grid.ofRows
private theorem box12112_14_gram190_run0_eq : (box12112_14_gram189_left.bind (run row12112Orientation.signs 22 0x9862863286919271326161988296819672859183816386929362753271329271928672857283918386328132)) = box12112_14_gram190_run0 := by decide +kernel

private theorem box12112_14_gram190_run : box12112_14_gram189_left.bind (run row12112Orientation.signs 22 0x9862863286919271326161988296819672859183816386929362753271329271928672857283918386328132) = box12112_14_gram190_run0 :=
  box12112_14_gram190_run0_eq

def box12112_14_gram190 : Tree 12 := .close 22 0x9862863286919271326161988296819672859183816386929362753271329271928672857283918386328132
private theorem box12112_14_gram190_checked : box12112_14_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram190_run (by decide +kernel)

private def box12112_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram189_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_14_gram191_run0 : Option (Grid 12) := box12112_14_gram191_run0Rows.map Grid.ofRows
private theorem box12112_14_gram191_run0_eq : (box12112_14_gram189_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_14_gram191_run0 := by decide +kernel

private theorem box12112_14_gram191_run : box12112_14_gram189_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_14_gram191_run0 :=
  box12112_14_gram191_run0_eq

private def box12112_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram191_run0 0 0 2 3 (42357297202999) false).map Grid.toRows)
private def box12112_14_gram191_left : Option (Grid 12) := box12112_14_gram191_leftRows.map Grid.ofRows
private theorem box12112_14_gram191_left_eq : splitChild? row12112Orientation.signs box12112_14_gram191_run0 0 0 2 3 (42357297202999) false = box12112_14_gram191_left := by decide +kernel

private def box12112_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram191_run0 0 0 2 3 (42357297202999) true).map Grid.toRows)
private def box12112_14_gram191_right : Option (Grid 12) := box12112_14_gram191_rightRows.map Grid.ofRows
private theorem box12112_14_gram191_right_eq : splitChild? row12112Orientation.signs box12112_14_gram191_run0 0 0 2 3 (42357297202999) true = box12112_14_gram191_right := by decide +kernel

private def box12112_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram191_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130))).map Grid.toRows)
private def box12112_14_gram192_run0 : Option (Grid 12) := box12112_14_gram192_run0Rows.map Grid.ofRows
private theorem box12112_14_gram192_run0_eq : (box12112_14_gram191_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130)) = box12112_14_gram192_run0 := by decide +kernel

private theorem box12112_14_gram192_run : box12112_14_gram191_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130) = box12112_14_gram192_run0 :=
  box12112_14_gram192_run0_eq

def box12112_14_gram192 : Tree 12 := .close 17 0xb1a5b563b372b172653271325132b276a19476837283918353829362863281322130
private theorem box12112_14_gram192_checked : box12112_14_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram191_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram192_run (by decide +kernel)

private def box12112_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram191_right.bind (run row12112Orientation.signs 9 0x619881969183816393628632813261322130))).map Grid.toRows)
private def box12112_14_gram193_run0 : Option (Grid 12) := box12112_14_gram193_run0Rows.map Grid.ofRows
private theorem box12112_14_gram193_run0_eq : (box12112_14_gram191_right.bind (run row12112Orientation.signs 9 0x619881969183816393628632813261322130)) = box12112_14_gram193_run0 := by decide +kernel

private theorem box12112_14_gram193_run : box12112_14_gram191_right.bind (run row12112Orientation.signs 9 0x619881969183816393628632813261322130) = box12112_14_gram193_run0 :=
  box12112_14_gram193_run0_eq

def box12112_14_gram193 : Tree 12 := .close 9 0x619881969183816393628632813261322130
private theorem box12112_14_gram193_checked : box12112_14_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram193_run (by decide +kernel)

def box12112_14_gram191 : Tree 12 := .split 1 0x8652 2 3 (42357297202999) box12112_14_gram192 box12112_14_gram193
private theorem box12112_14_gram191_checked : box12112_14_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram191_run box12112_14_gram191_left_eq box12112_14_gram191_right_eq box12112_14_gram192_checked box12112_14_gram193_checked

def box12112_14_gram189 : Tree 12 := .split 3 0xb16593626132 2 8 (-148617386513094) box12112_14_gram190 box12112_14_gram191
private theorem box12112_14_gram189_checked : box12112_14_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram189_run box12112_14_gram189_left_eq box12112_14_gram189_right_eq box12112_14_gram190_checked box12112_14_gram191_checked

private def box12112_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram188_right.bind (run row12112Orientation.signs 7 0xb165936250628652653261326032))).map Grid.toRows)
private def box12112_14_gram194_run0 : Option (Grid 12) := box12112_14_gram194_run0Rows.map Grid.ofRows
private theorem box12112_14_gram194_run0_eq : (box12112_14_gram188_right.bind (run row12112Orientation.signs 7 0xb165936250628652653261326032)) = box12112_14_gram194_run0 := by decide +kernel

private theorem box12112_14_gram194_run : box12112_14_gram188_right.bind (run row12112Orientation.signs 7 0xb165936250628652653261326032) = box12112_14_gram194_run0 :=
  box12112_14_gram194_run0_eq

private def box12112_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram194_run0 0 0 2 8 (-148617386513094) false).map Grid.toRows)
private def box12112_14_gram194_left : Option (Grid 12) := box12112_14_gram194_leftRows.map Grid.ofRows
private theorem box12112_14_gram194_left_eq : splitChild? row12112Orientation.signs box12112_14_gram194_run0 0 0 2 8 (-148617386513094) false = box12112_14_gram194_left := by decide +kernel

private def box12112_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram194_run0 0 0 2 8 (-148617386513094) true).map Grid.toRows)
private def box12112_14_gram194_right : Option (Grid 12) := box12112_14_gram194_rightRows.map Grid.ofRows
private theorem box12112_14_gram194_right_eq : splitChild? row12112Orientation.signs box12112_14_gram194_run0 0 0 2 8 (-148617386513094) true = box12112_14_gram194_right := by decide +kernel

private def box12112_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram194_left.bind (run row12112Orientation.signs 26 0x61946481869064808692849192719071403181967285819391839362906275327132703243919271928672839183805286328132))).map Grid.toRows)
private def box12112_14_gram195_run0 : Option (Grid 12) := box12112_14_gram195_run0Rows.map Grid.ofRows
private theorem box12112_14_gram195_run0_eq : (box12112_14_gram194_left.bind (run row12112Orientation.signs 26 0x61946481869064808692849192719071403181967285819391839362906275327132703243919271928672839183805286328132)) = box12112_14_gram195_run0 := by decide +kernel

private theorem box12112_14_gram195_run : box12112_14_gram194_left.bind (run row12112Orientation.signs 26 0x61946481869064808692849192719071403181967285819391839362906275327132703243919271928672839183805286328132) = box12112_14_gram195_run0 :=
  box12112_14_gram195_run0_eq

def box12112_14_gram195 : Tree 12 := .close 26 0x61946481869064808692849192719071403181967285819391839362906275327132703243919271928672839183805286328132
private theorem box12112_14_gram195_checked : box12112_14_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram194_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram195_run (by decide +kernel)

private def box12112_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram194_right.bind (run row12112Orientation.signs 24 0x51bab1a5b563b372a152a2b1b1a5b563b132b263b372b263b372b263b372b263b372b2767632a1947683728391838132))).map Grid.toRows)
private def box12112_14_gram196_run0 : Option (Grid 12) := box12112_14_gram196_run0Rows.map Grid.ofRows
private theorem box12112_14_gram196_run0_eq : (box12112_14_gram194_right.bind (run row12112Orientation.signs 24 0x51bab1a5b563b372a152a2b1b1a5b563b132b263b372b263b372b263b372b263b372b2767632a1947683728391838132)) = box12112_14_gram196_run0 := by decide +kernel

private theorem box12112_14_gram196_run : box12112_14_gram194_right.bind (run row12112Orientation.signs 24 0x51bab1a5b563b372a152a2b1b1a5b563b132b263b372b263b372b263b372b263b372b2767632a1947683728391838132) = box12112_14_gram196_run0 :=
  box12112_14_gram196_run0_eq

def box12112_14_gram196 : Tree 12 := .close 24 0x51bab1a5b563b372a152a2b1b1a5b563b132b263b372b263b372b263b372b263b372b2767632a1947683728391838132
private theorem box12112_14_gram196_checked : box12112_14_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram194_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram196_run (by decide +kernel)

def box12112_14_gram194 : Tree 12 := .split 7 0xb165936250628652653261326032 2 8 (-148617386513094) box12112_14_gram195 box12112_14_gram196
private theorem box12112_14_gram194_checked : box12112_14_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram194_run box12112_14_gram194_left_eq box12112_14_gram194_right_eq box12112_14_gram195_checked box12112_14_gram196_checked

def box12112_14_gram188 : Tree 12 := .split 13 0x7132927172857532728575327521728372638652863251322130 3 6 (-20791561235030) box12112_14_gram189 box12112_14_gram194
private theorem box12112_14_gram188_checked : box12112_14_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram176_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram188_run box12112_14_gram188_left_eq box12112_14_gram188_right_eq box12112_14_gram189_checked box12112_14_gram194_checked

def box12112_14_gram176 : Tree 12 := .split 0 0x0 2 3 (35287065292926) box12112_14_gram177 box12112_14_gram188
private theorem box12112_14_gram176_checked : box12112_14_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram176_run box12112_14_gram176_left_eq box12112_14_gram176_right_eq box12112_14_gram177_checked box12112_14_gram188_checked

private def box12112_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram175_right.bind (run row12112Orientation.signs 2 0x72638652))).map Grid.toRows)
private def box12112_14_gram197_run0 : Option (Grid 12) := box12112_14_gram197_run0Rows.map Grid.ofRows
private theorem box12112_14_gram197_run0_eq : (box12112_14_gram175_right.bind (run row12112Orientation.signs 2 0x72638652)) = box12112_14_gram197_run0 := by decide +kernel

private theorem box12112_14_gram197_run : box12112_14_gram175_right.bind (run row12112Orientation.signs 2 0x72638652) = box12112_14_gram197_run0 :=
  box12112_14_gram197_run0_eq

private def box12112_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram197_run0 0 0 2 3 (35287065292926) false).map Grid.toRows)
private def box12112_14_gram197_left : Option (Grid 12) := box12112_14_gram197_leftRows.map Grid.ofRows
private theorem box12112_14_gram197_left_eq : splitChild? row12112Orientation.signs box12112_14_gram197_run0 0 0 2 3 (35287065292926) false = box12112_14_gram197_left := by decide +kernel

private def box12112_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram197_run0 0 0 2 3 (35287065292926) true).map Grid.toRows)
private def box12112_14_gram197_right : Option (Grid 12) := box12112_14_gram197_rightRows.map Grid.ofRows
private theorem box12112_14_gram197_right_eq : splitChild? row12112Orientation.signs box12112_14_gram197_run0 0 0 2 3 (35287065292926) true = box12112_14_gram197_right := by decide +kernel

private def box12112_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram197_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b263b832b532653251324031b3875386b873b263b372b83265324381b263b37281324210b276b16576837283b263816386322130))).map Grid.toRows)
private def box12112_14_gram198_run0 : Option (Grid 12) := box12112_14_gram198_run0Rows.map Grid.ofRows
private theorem box12112_14_gram198_run0_eq : (box12112_14_gram197_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b263b832b532653251324031b3875386b873b263b372b83265324381b263b37281324210b276b16576837283b263816386322130)) = box12112_14_gram198_run0 := by decide +kernel

private def box12112_14_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram198_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054ba))).map Grid.toRows)
private def box12112_14_gram198_run32 : Option (Grid 12) := box12112_14_gram198_run32Rows.map Grid.ofRows
private theorem box12112_14_gram198_run32_eq : (box12112_14_gram198_run0.bind (run row12112Orientation.signs 16 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054ba)) = box12112_14_gram198_run32 := by decide +kernel

private theorem box12112_14_gram198_run : box12112_14_gram197_left.bind (run row12112Orientation.signs 48 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b263b832b532653251324031b3875386b873b263b372b83265324381b263b37281324210b276b16576837283b263816386322130) = box12112_14_gram198_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b263b832b532653251324031b3875386b873b263b372b83265324381b263b37281324210b276b16576837283b263816386322130 box12112_14_gram198_run0_eq (box12112_14_gram198_run32_eq)

def box12112_14_gram198 : Tree 12 := .close 48 0x51baa1b8a187a8b5b1a4b873b563a152b5326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b263b832b532653251324031b3875386b873b263b372b83265324381b263b37281324210b276b16576837283b263816386322130
private theorem box12112_14_gram198_checked : box12112_14_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram198_run (by decide +kernel)

private def box12112_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276b165768372837263816386322130))).map Grid.toRows)
private def box12112_14_gram199_run0 : Option (Grid 12) := box12112_14_gram199_run0Rows.map Grid.ofRows
private theorem box12112_14_gram199_run0_eq : (box12112_14_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276b165768372837263816386322130)) = box12112_14_gram199_run0 := by decide +kernel

private theorem box12112_14_gram199_run : box12112_14_gram197_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b276b165768372837263816386322130) = box12112_14_gram199_run0 :=
  box12112_14_gram199_run0_eq

private def box12112_14_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram199_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram199_left : Option (Grid 12) := box12112_14_gram199_leftRows.map Grid.ofRows
private theorem box12112_14_gram199_left_eq : splitChild? row12112Orientation.signs box12112_14_gram199_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram199_left := by decide +kernel

private def box12112_14_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram199_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram199_right : Option (Grid 12) := box12112_14_gram199_rightRows.map Grid.ofRows
private theorem box12112_14_gram199_right_eq : splitChild? row12112Orientation.signs box12112_14_gram199_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram199_right := by decide +kernel

private def box12112_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram199_left.bind (run row12112Orientation.signs 24 0xa8b5a285b8738673b563b2637263b372b832b5325386a8b576b3b8738673b563b2637263b372b832653276b3b263b372))).map Grid.toRows)
private def box12112_14_gram200_run0 : Option (Grid 12) := box12112_14_gram200_run0Rows.map Grid.ofRows
private theorem box12112_14_gram200_run0_eq : (box12112_14_gram199_left.bind (run row12112Orientation.signs 24 0xa8b5a285b8738673b563b2637263b372b832b5325386a8b576b3b8738673b563b2637263b372b832653276b3b263b372)) = box12112_14_gram200_run0 := by decide +kernel

private theorem box12112_14_gram200_run : box12112_14_gram199_left.bind (run row12112Orientation.signs 24 0xa8b5a285b8738673b563b2637263b372b832b5325386a8b576b3b8738673b563b2637263b372b832653276b3b263b372) = box12112_14_gram200_run0 :=
  box12112_14_gram200_run0_eq

private def box12112_14_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram200_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram200_left : Option (Grid 12) := box12112_14_gram200_leftRows.map Grid.ofRows
private theorem box12112_14_gram200_left_eq : splitChild? row12112Orientation.signs box12112_14_gram200_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram200_left := by decide +kernel

private def box12112_14_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram200_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram200_right : Option (Grid 12) := box12112_14_gram200_rightRows.map Grid.ofRows
private theorem box12112_14_gram200_right_eq : splitChild? row12112Orientation.signs box12112_14_gram200_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram200_right := by decide +kernel

private def box12112_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram200_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563a1829182b3726532b13251329286a2857283538286328132))).map Grid.toRows)
private def box12112_14_gram201_run0 : Option (Grid 12) := box12112_14_gram201_run0Rows.map Grid.ofRows
private theorem box12112_14_gram201_run0_eq : (box12112_14_gram200_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563a1829182b3726532b13251329286a2857283538286328132)) = box12112_14_gram201_run0 := by decide +kernel

private theorem box12112_14_gram201_run : box12112_14_gram200_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563a1829182b3726532b13251329286a2857283538286328132) = box12112_14_gram201_run0 :=
  box12112_14_gram201_run0_eq

def box12112_14_gram201 : Tree 12 := .close 15 0xb1a5a194b563a1829182b3726532b13251329286a2857283538286328132
private theorem box12112_14_gram201_checked : box12112_14_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram201_run (by decide +kernel)

private def box12112_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram200_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56365825382a1825182b372b8328632b13281325132))).map Grid.toRows)
private def box12112_14_gram202_run0 : Option (Grid 12) := box12112_14_gram202_run0Rows.map Grid.ofRows
private theorem box12112_14_gram202_run0_eq : (box12112_14_gram200_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56365825382a1825182b372b8328632b13281325132)) = box12112_14_gram202_run0 := by decide +kernel

private theorem box12112_14_gram202_run : box12112_14_gram200_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56365825382a1825182b372b8328632b13281325132) = box12112_14_gram202_run0 :=
  box12112_14_gram202_run0_eq

def box12112_14_gram202 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56365825382a1825182b372b8328632b13281325132
private theorem box12112_14_gram202_checked : box12112_14_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram202_run (by decide +kernel)

def box12112_14_gram200 : Tree 12 := .split 24 0xa8b5a285b8738673b563b2637263b372b832b5325386a8b576b3b8738673b563b2637263b372b832653276b3b263b372 2 8 (-125440880142128) box12112_14_gram201 box12112_14_gram202
private theorem box12112_14_gram200_checked : box12112_14_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram200_run box12112_14_gram200_left_eq box12112_14_gram200_right_eq box12112_14_gram201_checked box12112_14_gram202_checked

private def box12112_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram199_right.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b8738673b563b2637263b3726532538676b3b263b372b83286326532))).map Grid.toRows)
private def box12112_14_gram203_run0 : Option (Grid 12) := box12112_14_gram203_run0Rows.map Grid.ofRows
private theorem box12112_14_gram203_run0_eq : (box12112_14_gram199_right.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b8738673b563b2637263b3726532538676b3b263b372b83286326532)) = box12112_14_gram203_run0 := by decide +kernel

private theorem box12112_14_gram203_run : box12112_14_gram199_right.bind (run row12112Orientation.signs 26 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b8738673b563b2637263b3726532538676b3b263b372b83286326532) = box12112_14_gram203_run0 :=
  box12112_14_gram203_run0_eq

def box12112_14_gram203 : Tree 12 := .close 26 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b8738673b563b2637263b3726532538676b3b263b372b83286326532
private theorem box12112_14_gram203_checked : box12112_14_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram199_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram203_run (by decide +kernel)

def box12112_14_gram199 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b276b165768372837263816386322130 3 6 (-20791561235030) box12112_14_gram200 box12112_14_gram203
private theorem box12112_14_gram199_checked : box12112_14_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram199_run box12112_14_gram199_left_eq box12112_14_gram199_right_eq box12112_14_gram200_checked box12112_14_gram203_checked

def box12112_14_gram197 : Tree 12 := .split 2 0x72638652 2 3 (35287065292926) box12112_14_gram198 box12112_14_gram199
private theorem box12112_14_gram197_checked : box12112_14_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram197_run box12112_14_gram197_left_eq box12112_14_gram197_right_eq box12112_14_gram198_checked box12112_14_gram199_checked

def box12112_14_gram175 : Tree 12 := .split 4 0x5163516265326132 2 8 (-137029133327611) box12112_14_gram176 box12112_14_gram197
theorem box12112_14_gram175_checked : box12112_14_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram175_run box12112_14_gram175_left_eq box12112_14_gram175_right_eq box12112_14_gram176_checked box12112_14_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
