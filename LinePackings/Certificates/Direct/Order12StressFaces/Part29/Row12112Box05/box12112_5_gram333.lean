module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box05.Bounds

/-! # Gram checks for row 12112 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_5_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram281_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_5_gram333_run0 : Option (Grid 12) := box12112_5_gram333_run0Rows.map Grid.ofRows
private theorem box12112_5_gram333_run0_eq : (box12112_5_gram281_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_5_gram333_run0 := by decide +kernel

private theorem box12112_5_gram333_run : box12112_5_gram281_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_5_gram333_run0 :=
  box12112_5_gram333_run0_eq

private def box12112_5_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram333_run0 0 0 2 8 (-157744806918971) false).map Grid.toRows)
private def box12112_5_gram333_left : Option (Grid 12) := box12112_5_gram333_leftRows.map Grid.ofRows
private theorem box12112_5_gram333_left_eq : splitChild? row12112Orientation.signs box12112_5_gram333_run0 0 0 2 8 (-157744806918971) false = box12112_5_gram333_left := by decide +kernel

private def box12112_5_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram333_run0 0 0 2 8 (-157744806918971) true).map Grid.toRows)
private def box12112_5_gram333_right : Option (Grid 12) := box12112_5_gram333_rightRows.map Grid.ofRows
private theorem box12112_5_gram333_right_eq : splitChild? row12112Orientation.signs box12112_5_gram333_run0 0 0 2 8 (-157744806918971) true = box12112_5_gram333_right := by decide +kernel

private def box12112_5_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram333_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_5_gram334_run0 : Option (Grid 12) := box12112_5_gram334_run0Rows.map Grid.ofRows
private theorem box12112_5_gram334_run0_eq : (box12112_5_gram333_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_5_gram334_run0 := by decide +kernel

private theorem box12112_5_gram334_run : box12112_5_gram333_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_5_gram334_run0 :=
  box12112_5_gram334_run0_eq

private def box12112_5_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram334_run0 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram334_left : Option (Grid 12) := box12112_5_gram334_leftRows.map Grid.ofRows
private theorem box12112_5_gram334_left_eq : splitChild? row12112Orientation.signs box12112_5_gram334_run0 0 0 2 3 (46871255693952) false = box12112_5_gram334_left := by decide +kernel

private def box12112_5_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram334_run0 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram334_right : Option (Grid 12) := box12112_5_gram334_rightRows.map Grid.ofRows
private theorem box12112_5_gram334_right_eq : splitChild? row12112Orientation.signs box12112_5_gram334_run0 0 0 2 3 (46871255693952) true = box12112_5_gram334_right := by decide +kernel

private def box12112_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram334_left.bind (run row12112Orientation.signs 7 0xb173b387b873b3627283b2632130))).map Grid.toRows)
private def box12112_5_gram335_run0 : Option (Grid 12) := box12112_5_gram335_run0Rows.map Grid.ofRows
private theorem box12112_5_gram335_run0_eq : (box12112_5_gram334_left.bind (run row12112Orientation.signs 7 0xb173b387b873b3627283b2632130)) = box12112_5_gram335_run0 := by decide +kernel

private theorem box12112_5_gram335_run : box12112_5_gram334_left.bind (run row12112Orientation.signs 7 0xb173b387b873b3627283b2632130) = box12112_5_gram335_run0 :=
  box12112_5_gram335_run0_eq

private def box12112_5_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram335_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram335_left : Option (Grid 12) := box12112_5_gram335_leftRows.map Grid.ofRows
private theorem box12112_5_gram335_left_eq : splitChild? row12112Orientation.signs box12112_5_gram335_run0 0 0 3 6 (83995899554822) false = box12112_5_gram335_left := by decide +kernel

private def box12112_5_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram335_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram335_right : Option (Grid 12) := box12112_5_gram335_rightRows.map Grid.ofRows
private theorem box12112_5_gram335_right_eq : splitChild? row12112Orientation.signs box12112_5_gram335_run0 0 0 3 6 (83995899554822) true = box12112_5_gram335_right := by decide +kernel

private def box12112_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram335_left.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_5_gram336_run0 : Option (Grid 12) := box12112_5_gram336_run0Rows.map Grid.ofRows
private theorem box12112_5_gram336_run0_eq : (box12112_5_gram335_left.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_5_gram336_run0 := by decide +kernel

private theorem box12112_5_gram336_run : box12112_5_gram335_left.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_5_gram336_run0 :=
  box12112_5_gram336_run0_eq

private def box12112_5_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram336_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram336_left : Option (Grid 12) := box12112_5_gram336_leftRows.map Grid.ofRows
private theorem box12112_5_gram336_left_eq : splitChild? row12112Orientation.signs box12112_5_gram336_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram336_left := by decide +kernel

private def box12112_5_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram336_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram336_right : Option (Grid 12) := box12112_5_gram336_rightRows.map Grid.ofRows
private theorem box12112_5_gram336_right_eq : splitChild? row12112Orientation.signs box12112_5_gram336_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram336_right := by decide +kernel

private def box12112_5_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram336_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram337_run0 : Option (Grid 12) := box12112_5_gram337_run0Rows.map Grid.ofRows
private theorem box12112_5_gram337_run0_eq : (box12112_5_gram336_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram337_run0 := by decide +kernel

private theorem box12112_5_gram337_run : box12112_5_gram336_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram337_run0 :=
  box12112_5_gram337_run0_eq

def box12112_5_gram337 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram337_checked : box12112_5_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram337_run (by decide +kernel)

private def box12112_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram336_right.bind (run row12112Orientation.signs 32 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b372728576b3b263b372b362b13275b8b873b563b263b372b36272857563b26376b2b372b263b372b36272857563b26376b2b372b362b263b372b263b372b3627285b263))).map Grid.toRows)
private def box12112_5_gram338_run0 : Option (Grid 12) := box12112_5_gram338_run0Rows.map Grid.ofRows
private theorem box12112_5_gram338_run0_eq : (box12112_5_gram336_right.bind (run row12112Orientation.signs 32 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b372728576b3b263b372b362b13275b8b873b563b263b372b36272857563b26376b2b372b263b372b36272857563b26376b2b372b362b263b372b263b372b3627285b263)) = box12112_5_gram338_run0 := by decide +kernel

private def box12112_5_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram338_run0.bind (run row12112Orientation.signs 32 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b3727285))).map Grid.toRows)
private def box12112_5_gram338_run32 : Option (Grid 12) := box12112_5_gram338_run32Rows.map Grid.ofRows
private theorem box12112_5_gram338_run32_eq : (box12112_5_gram338_run0.bind (run row12112Orientation.signs 32 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b3727285)) = box12112_5_gram338_run32 := by decide +kernel

private def box12112_5_gram338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram338_run32.bind (run row12112Orientation.signs 2 0xa2b8a3b7))).map Grid.toRows)
private def box12112_5_gram338_run64 : Option (Grid 12) := box12112_5_gram338_run64Rows.map Grid.ofRows
private theorem box12112_5_gram338_run64_eq : (box12112_5_gram338_run32.bind (run row12112Orientation.signs 2 0xa2b8a3b7)) = box12112_5_gram338_run64 := by decide +kernel

private theorem box12112_5_gram338_run : box12112_5_gram336_right.bind (run row12112Orientation.signs 66 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b372728576b3b263b372b362b13275b8b873b563b263b372b36272857563b26376b2b372b263b372b36272857563b26376b2b372b362b263b372b263b372b3627285b263) = box12112_5_gram338_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b372728576b3b263b372b362b13275b8b873b563b263b372b36272857563b26376b2b372b263b372b36272857563b26376b2b372b362b263b372b263b372b3627285b263 box12112_5_gram338_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b3727285 box12112_5_gram338_run32_eq (box12112_5_gram338_run64_eq))

private def box12112_5_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram338_run64 0 0 2 3 (31580955395950) false).map Grid.toRows)
private def box12112_5_gram338_left : Option (Grid 12) := box12112_5_gram338_leftRows.map Grid.ofRows
private theorem box12112_5_gram338_left_eq : splitChild? row12112Orientation.signs box12112_5_gram338_run64 0 0 2 3 (31580955395950) false = box12112_5_gram338_left := by decide +kernel

private def box12112_5_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram338_run64 0 0 2 3 (31580955395950) true).map Grid.toRows)
private def box12112_5_gram338_right : Option (Grid 12) := box12112_5_gram338_rightRows.map Grid.ofRows
private theorem box12112_5_gram338_right_eq : splitChild? row12112Orientation.signs box12112_5_gram338_run64 0 0 2 3 (31580955395950) true = box12112_5_gram338_right := by decide +kernel

private def box12112_5_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram338_left.bind (run row12112Orientation.signs 14 0x21a3a253a352a1322130a3b8a2b832b6a8b5b583b873b563b372b362))).map Grid.toRows)
private def box12112_5_gram339_run0 : Option (Grid 12) := box12112_5_gram339_run0Rows.map Grid.ofRows
private theorem box12112_5_gram339_run0_eq : (box12112_5_gram338_left.bind (run row12112Orientation.signs 14 0x21a3a253a352a1322130a3b8a2b832b6a8b5b583b873b563b372b362)) = box12112_5_gram339_run0 := by decide +kernel

private theorem box12112_5_gram339_run : box12112_5_gram338_left.bind (run row12112Orientation.signs 14 0x21a3a253a352a1322130a3b8a2b832b6a8b5b583b873b563b372b362) = box12112_5_gram339_run0 :=
  box12112_5_gram339_run0_eq

def box12112_5_gram339 : Tree 12 := .close 14 0x21a3a253a352a1322130a3b8a2b832b6a8b5b583b873b563b372b362
private theorem box12112_5_gram339_checked : box12112_5_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram339_run (by decide +kernel)

private def box12112_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram338_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b3729172b362a1526532b132713251322130))).map Grid.toRows)
private def box12112_5_gram340_run0 : Option (Grid 12) := box12112_5_gram340_run0Rows.map Grid.ofRows
private theorem box12112_5_gram340_run0_eq : (box12112_5_gram338_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b3729172b362a1526532b132713251322130)) = box12112_5_gram340_run0 := by decide +kernel

private theorem box12112_5_gram340_run : box12112_5_gram338_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563b3729172b362a1526532b132713251322130) = box12112_5_gram340_run0 :=
  box12112_5_gram340_run0_eq

def box12112_5_gram340 : Tree 12 := .close 12 0xb1a5a194b563b3729172b362a1526532b132713251322130
private theorem box12112_5_gram340_checked : box12112_5_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram340_run (by decide +kernel)

def box12112_5_gram338 : Tree 12 := .split 66 0xa2b8a3b7a8b5a285728572b3b873b5637563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263b372b362728576b37563b26351b2b372728576b3b263b372b362b13275b8b873b563b263b372b36272857563b26376b2b372b263b372b36272857563b26376b2b372b362b263b372b263b372b3627285b263 2 3 (31580955395950) box12112_5_gram339 box12112_5_gram340
private theorem box12112_5_gram338_checked : box12112_5_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram338_run box12112_5_gram338_left_eq box12112_5_gram338_right_eq box12112_5_gram339_checked box12112_5_gram340_checked

def box12112_5_gram336 : Tree 12 := .split 3 0x756376836532 2 8 (-181320498889142) box12112_5_gram337 box12112_5_gram338
private theorem box12112_5_gram336_checked : box12112_5_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram336_run box12112_5_gram336_left_eq box12112_5_gram336_right_eq box12112_5_gram337_checked box12112_5_gram338_checked

private def box12112_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram335_right.bind (run row12112Orientation.signs 19 0x53b8b38776b3b873b563b362b387b873b263b362b387b873b263b3626532b387b873b263b362))).map Grid.toRows)
private def box12112_5_gram341_run0 : Option (Grid 12) := box12112_5_gram341_run0Rows.map Grid.ofRows
private theorem box12112_5_gram341_run0_eq : (box12112_5_gram335_right.bind (run row12112Orientation.signs 19 0x53b8b38776b3b873b563b362b387b873b263b362b387b873b263b3626532b387b873b263b362)) = box12112_5_gram341_run0 := by decide +kernel

private theorem box12112_5_gram341_run : box12112_5_gram335_right.bind (run row12112Orientation.signs 19 0x53b8b38776b3b873b563b362b387b873b263b362b387b873b263b3626532b387b873b263b362) = box12112_5_gram341_run0 :=
  box12112_5_gram341_run0_eq

private def box12112_5_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram341_run0 0 0 2 8 (-181320498889142) false).map Grid.toRows)
private def box12112_5_gram341_left : Option (Grid 12) := box12112_5_gram341_leftRows.map Grid.ofRows
private theorem box12112_5_gram341_left_eq : splitChild? row12112Orientation.signs box12112_5_gram341_run0 0 0 2 8 (-181320498889142) false = box12112_5_gram341_left := by decide +kernel

private def box12112_5_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram341_run0 0 0 2 8 (-181320498889142) true).map Grid.toRows)
private def box12112_5_gram341_right : Option (Grid 12) := box12112_5_gram341_rightRows.map Grid.ofRows
private theorem box12112_5_gram341_right_eq : splitChild? row12112Orientation.signs box12112_5_gram341_run0 0 0 2 8 (-181320498889142) true = box12112_5_gram341_right := by decide +kernel

private def box12112_5_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram341_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_5_gram342_run0 : Option (Grid 12) := box12112_5_gram342_run0Rows.map Grid.ofRows
private theorem box12112_5_gram342_run0_eq : (box12112_5_gram341_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_5_gram342_run0 := by decide +kernel

private theorem box12112_5_gram342_run : box12112_5_gram341_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_5_gram342_run0 :=
  box12112_5_gram342_run0_eq

def box12112_5_gram342 : Tree 12 := .close 1 0x8120
private theorem box12112_5_gram342_checked : box12112_5_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram342_run (by decide +kernel)

private def box12112_5_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram341_right.bind (run row12112Orientation.signs 9 0x32b6b285b583b873b372b36272857563b263))).map Grid.toRows)
private def box12112_5_gram343_run0 : Option (Grid 12) := box12112_5_gram343_run0Rows.map Grid.ofRows
private theorem box12112_5_gram343_run0_eq : (box12112_5_gram341_right.bind (run row12112Orientation.signs 9 0x32b6b285b583b873b372b36272857563b263)) = box12112_5_gram343_run0 := by decide +kernel

private theorem box12112_5_gram343_run : box12112_5_gram341_right.bind (run row12112Orientation.signs 9 0x32b6b285b583b873b372b36272857563b263) = box12112_5_gram343_run0 :=
  box12112_5_gram343_run0_eq

def box12112_5_gram343 : Tree 12 := .close 9 0x32b6b285b583b873b372b36272857563b263
private theorem box12112_5_gram343_checked : box12112_5_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram343_run (by decide +kernel)

def box12112_5_gram341 : Tree 12 := .split 19 0x53b8b38776b3b873b563b362b387b873b263b362b387b873b263b3626532b387b873b263b362 2 8 (-181320498889142) box12112_5_gram342 box12112_5_gram343
private theorem box12112_5_gram341_checked : box12112_5_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram341_run box12112_5_gram341_left_eq box12112_5_gram341_right_eq box12112_5_gram342_checked box12112_5_gram343_checked

def box12112_5_gram335 : Tree 12 := .split 7 0xb173b387b873b3627283b2632130 3 6 (83995899554822) box12112_5_gram336 box12112_5_gram341
private theorem box12112_5_gram335_checked : box12112_5_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram335_run box12112_5_gram335_left_eq box12112_5_gram335_right_eq box12112_5_gram336_checked box12112_5_gram341_checked

private def box12112_5_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram334_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_5_gram344_run0 : Option (Grid 12) := box12112_5_gram344_run0Rows.map Grid.ofRows
private theorem box12112_5_gram344_run0_eq : (box12112_5_gram334_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_5_gram344_run0 := by decide +kernel

private theorem box12112_5_gram344_run : box12112_5_gram334_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_5_gram344_run0 :=
  box12112_5_gram344_run0_eq

def box12112_5_gram344 : Tree 12 := .close 1 0x8032
private theorem box12112_5_gram344_checked : box12112_5_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram344_run (by decide +kernel)

def box12112_5_gram334 : Tree 12 := .split 1 0x8652 2 3 (46871255693952) box12112_5_gram335 box12112_5_gram344
private theorem box12112_5_gram334_checked : box12112_5_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram334_run box12112_5_gram334_left_eq box12112_5_gram334_right_eq box12112_5_gram335_checked box12112_5_gram344_checked

private def box12112_5_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram333_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_5_gram345_run0 : Option (Grid 12) := box12112_5_gram345_run0Rows.map Grid.ofRows
private theorem box12112_5_gram345_run0_eq : (box12112_5_gram333_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_5_gram345_run0 := by decide +kernel

private theorem box12112_5_gram345_run : box12112_5_gram333_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_5_gram345_run0 :=
  box12112_5_gram345_run0_eq

private def box12112_5_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram345_run0 0 0 2 3 (46871255693952) false).map Grid.toRows)
private def box12112_5_gram345_left : Option (Grid 12) := box12112_5_gram345_leftRows.map Grid.ofRows
private theorem box12112_5_gram345_left_eq : splitChild? row12112Orientation.signs box12112_5_gram345_run0 0 0 2 3 (46871255693952) false = box12112_5_gram345_left := by decide +kernel

private def box12112_5_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram345_run0 0 0 2 3 (46871255693952) true).map Grid.toRows)
private def box12112_5_gram345_right : Option (Grid 12) := box12112_5_gram345_rightRows.map Grid.ofRows
private theorem box12112_5_gram345_right_eq : splitChild? row12112Orientation.signs box12112_5_gram345_run0 0 0 2 3 (46871255693952) true = box12112_5_gram345_right := by decide +kernel

private def box12112_5_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram345_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b173b362b387b873b263b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_5_gram346_run0 : Option (Grid 12) := box12112_5_gram346_run0Rows.map Grid.ofRows
private theorem box12112_5_gram346_run0_eq : (box12112_5_gram345_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b173b362b387b873b263b362b387b873b263b387b873b362b2632130)) = box12112_5_gram346_run0 := by decide +kernel

private theorem box12112_5_gram346_run : box12112_5_gram345_left.bind (run row12112Orientation.signs 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b173b362b387b873b263b362b387b873b263b387b873b362b2632130) = box12112_5_gram346_run0 :=
  box12112_5_gram346_run0_eq

private def box12112_5_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram346_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram346_left : Option (Grid 12) := box12112_5_gram346_leftRows.map Grid.ofRows
private theorem box12112_5_gram346_left_eq : splitChild? row12112Orientation.signs box12112_5_gram346_run0 0 0 3 6 (83995899554822) false = box12112_5_gram346_left := by decide +kernel

private def box12112_5_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram346_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram346_right : Option (Grid 12) := box12112_5_gram346_rightRows.map Grid.ofRows
private theorem box12112_5_gram346_right_eq : splitChild? row12112Orientation.signs box12112_5_gram346_run0 0 0 3 6 (83995899554822) true = box12112_5_gram346_right := by decide +kernel

private def box12112_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram346_left.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b132728582b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532))).map Grid.toRows)
private def box12112_5_gram347_run0 : Option (Grid 12) := box12112_5_gram347_run0Rows.map Grid.ofRows
private theorem box12112_5_gram347_run0_eq : (box12112_5_gram346_left.bind (run row12112Orientation.signs 32 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b132728582b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532)) = box12112_5_gram347_run0 := by decide +kernel

private def box12112_5_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram347_run0.bind (run row12112Orientation.signs 20 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b1327285))).map Grid.toRows)
private def box12112_5_gram347_run32 : Option (Grid 12) := box12112_5_gram347_run32Rows.map Grid.ofRows
private theorem box12112_5_gram347_run32_eq : (box12112_5_gram347_run0.bind (run row12112Orientation.signs 20 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b1327285)) = box12112_5_gram347_run32 := by decide +kernel

private theorem box12112_5_gram347_run : box12112_5_gram346_left.bind (run row12112Orientation.signs 52 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b132728582b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532) = box12112_5_gram347_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b132728582b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532 box12112_5_gram347_run0_eq (box12112_5_gram347_run32_eq)

def box12112_5_gram347 : Tree 12 := .close 52 0xb1a5a1949172a152b532b132713251322130a2b832b6a8b572b3b873b563b26351b2b372b132728582b3b873b5637563b2637263b372b362728576b382b3b873b263b372b36275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532
private theorem box12112_5_gram347_checked : box12112_5_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram347_run (by decide +kernel)

private def box12112_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram346_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_5_gram348_run0 : Option (Grid 12) := box12112_5_gram348_run0Rows.map Grid.ofRows
private theorem box12112_5_gram348_run0_eq : (box12112_5_gram346_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532)) = box12112_5_gram348_run0 := by decide +kernel

private theorem box12112_5_gram348_run : box12112_5_gram346_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532) = box12112_5_gram348_run0 :=
  box12112_5_gram348_run0_eq

def box12112_5_gram348 : Tree 12 := .close 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532
private theorem box12112_5_gram348_checked : box12112_5_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram348_run (by decide +kernel)

def box12112_5_gram346 : Tree 12 := .split 31 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b173b362b387b873b263b362b387b873b263b387b873b362b2632130 3 6 (83995899554822) box12112_5_gram347 box12112_5_gram348
private theorem box12112_5_gram346_checked : box12112_5_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram346_run box12112_5_gram346_left_eq box12112_5_gram346_right_eq box12112_5_gram347_checked box12112_5_gram348_checked

private def box12112_5_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram345_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130))).map Grid.toRows)
private def box12112_5_gram349_run0 : Option (Grid 12) := box12112_5_gram349_run0Rows.map Grid.ofRows
private theorem box12112_5_gram349_run0_eq : (box12112_5_gram345_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130)) = box12112_5_gram349_run0 := by decide +kernel

private theorem box12112_5_gram349_run : box12112_5_gram345_right.bind (run row12112Orientation.signs 6 0x513251205063653260322130) = box12112_5_gram349_run0 :=
  box12112_5_gram349_run0_eq

private def box12112_5_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram349_run0 0 0 3 6 (83995899554822) false).map Grid.toRows)
private def box12112_5_gram349_left : Option (Grid 12) := box12112_5_gram349_leftRows.map Grid.ofRows
private theorem box12112_5_gram349_left_eq : splitChild? row12112Orientation.signs box12112_5_gram349_run0 0 0 3 6 (83995899554822) false = box12112_5_gram349_left := by decide +kernel

private def box12112_5_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram349_run0 0 0 3 6 (83995899554822) true).map Grid.toRows)
private def box12112_5_gram349_right : Option (Grid 12) := box12112_5_gram349_rightRows.map Grid.ofRows
private theorem box12112_5_gram349_right_eq : splitChild? row12112Orientation.signs box12112_5_gram349_run0 0 0 3 6 (83995899554822) true = box12112_5_gram349_right := by decide +kernel

private def box12112_5_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram349_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_5_gram350_run0 : Option (Grid 12) := box12112_5_gram350_run0Rows.map Grid.ofRows
private theorem box12112_5_gram350_run0_eq : (box12112_5_gram349_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_5_gram350_run0 := by decide +kernel

private theorem box12112_5_gram350_run : box12112_5_gram349_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_5_gram350_run0 :=
  box12112_5_gram350_run0_eq

private def box12112_5_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram350_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram350_left : Option (Grid 12) := box12112_5_gram350_leftRows.map Grid.ofRows
private theorem box12112_5_gram350_left_eq : splitChild? row12112Orientation.signs box12112_5_gram350_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram350_left := by decide +kernel

private def box12112_5_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram350_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram350_right : Option (Grid 12) := box12112_5_gram350_rightRows.map Grid.ofRows
private theorem box12112_5_gram350_right_eq : splitChild? row12112Orientation.signs box12112_5_gram350_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram350_right := by decide +kernel

private def box12112_5_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram350_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283))).map Grid.toRows)
private def box12112_5_gram351_run0 : Option (Grid 12) := box12112_5_gram351_run0Rows.map Grid.ofRows
private theorem box12112_5_gram351_run0_eq : (box12112_5_gram350_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283)) = box12112_5_gram351_run0 := by decide +kernel

private theorem box12112_5_gram351_run : box12112_5_gram350_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283) = box12112_5_gram351_run0 :=
  box12112_5_gram351_run0_eq

private def box12112_5_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram351_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram351_left : Option (Grid 12) := box12112_5_gram351_leftRows.map Grid.ofRows
private theorem box12112_5_gram351_left_eq : splitChild? row12112Orientation.signs box12112_5_gram351_run0 0 0 2 3 (62161555991954) false = box12112_5_gram351_left := by decide +kernel

private def box12112_5_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram351_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram351_right : Option (Grid 12) := box12112_5_gram351_rightRows.map Grid.ofRows
private theorem box12112_5_gram351_right_eq : splitChild? row12112Orientation.signs box12112_5_gram351_run0 0 0 2 3 (62161555991954) true = box12112_5_gram351_right := by decide +kernel

private def box12112_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram351_left.bind (run row12112Orientation.signs 26 0xb1a5a194918351838173b56371b2b372b172b1a57285a1947283b563b263b372b362936291627532653281326132513292712130))).map Grid.toRows)
private def box12112_5_gram352_run0 : Option (Grid 12) := box12112_5_gram352_run0Rows.map Grid.ofRows
private theorem box12112_5_gram352_run0_eq : (box12112_5_gram351_left.bind (run row12112Orientation.signs 26 0xb1a5a194918351838173b56371b2b372b172b1a57285a1947283b563b263b372b362936291627532653281326132513292712130)) = box12112_5_gram352_run0 := by decide +kernel

private theorem box12112_5_gram352_run : box12112_5_gram351_left.bind (run row12112Orientation.signs 26 0xb1a5a194918351838173b56371b2b372b172b1a57285a1947283b563b263b372b362936291627532653281326132513292712130) = box12112_5_gram352_run0 :=
  box12112_5_gram352_run0_eq

def box12112_5_gram352 : Tree 12 := .close 26 0xb1a5a194918351838173b56371b2b372b172b1a57285a1947283b563b263b372b362936291627532653281326132513292712130
private theorem box12112_5_gram352_checked : box12112_5_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram352_run (by decide +kernel)

private def box12112_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram351_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a5a1947183b563b263b372b17291628152653281326132513292712130))).map Grid.toRows)
private def box12112_5_gram353_run0 : Option (Grid 12) := box12112_5_gram353_run0Rows.map Grid.ofRows
private theorem box12112_5_gram353_run0_eq : (box12112_5_gram351_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a5a1947183b563b263b372b17291628152653281326132513292712130)) = box12112_5_gram353_run0 := by decide +kernel

private theorem box12112_5_gram353_run : box12112_5_gram351_right.bind (run row12112Orientation.signs 26 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a5a1947183b563b263b372b17291628152653281326132513292712130) = box12112_5_gram353_run0 :=
  box12112_5_gram353_run0_eq

def box12112_5_gram353 : Tree 12 := .close 26 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a5a1947183b563b263b372b17291628152653281326132513292712130
private theorem box12112_5_gram353_checked : box12112_5_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram353_run (by decide +kernel)

def box12112_5_gram351 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b3727285b263b372b16275217285b263752172857283 2 3 (62161555991954) box12112_5_gram352 box12112_5_gram353
private theorem box12112_5_gram351_checked : box12112_5_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram351_run box12112_5_gram351_left_eq box12112_5_gram351_right_eq box12112_5_gram352_checked box12112_5_gram353_checked

private def box12112_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram350_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285))).map Grid.toRows)
private def box12112_5_gram354_run0 : Option (Grid 12) := box12112_5_gram354_run0Rows.map Grid.ofRows
private theorem box12112_5_gram354_run0_eq : (box12112_5_gram350_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285)) = box12112_5_gram354_run0 := by decide +kernel

private theorem box12112_5_gram354_run : box12112_5_gram350_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285) = box12112_5_gram354_run0 :=
  box12112_5_gram354_run0_eq

private def box12112_5_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram354_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram354_left : Option (Grid 12) := box12112_5_gram354_leftRows.map Grid.ofRows
private theorem box12112_5_gram354_left_eq : splitChild? row12112Orientation.signs box12112_5_gram354_run0 0 0 2 3 (62161555991954) false = box12112_5_gram354_left := by decide +kernel

private def box12112_5_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram354_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram354_right : Option (Grid 12) := box12112_5_gram354_rightRows.map Grid.ofRows
private theorem box12112_5_gram354_right_eq : splitChild? row12112Orientation.signs box12112_5_gram354_run0 0 0 2 3 (62161555991954) true = box12112_5_gram354_right := by decide +kernel

private def box12112_5_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram354_left.bind (run row12112Orientation.signs 15 0x217371b2b1a5a1947283b563b2637263b372916265326132513292712130))).map Grid.toRows)
private def box12112_5_gram355_run0 : Option (Grid 12) := box12112_5_gram355_run0Rows.map Grid.ofRows
private theorem box12112_5_gram355_run0_eq : (box12112_5_gram354_left.bind (run row12112Orientation.signs 15 0x217371b2b1a5a1947283b563b2637263b372916265326132513292712130)) = box12112_5_gram355_run0 := by decide +kernel

private theorem box12112_5_gram355_run : box12112_5_gram354_left.bind (run row12112Orientation.signs 15 0x217371b2b1a5a1947283b563b2637263b372916265326132513292712130) = box12112_5_gram355_run0 :=
  box12112_5_gram355_run0_eq

def box12112_5_gram355 : Tree 12 := .close 15 0x217371b2b1a5a1947283b563b2637263b372916265326132513292712130
private theorem box12112_5_gram355_checked : box12112_5_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram355_run (by decide +kernel)

private def box12112_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram354_right.bind (run row12112Orientation.signs 32 0xb372b36272b1b2a1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_5_gram356_run0 : Option (Grid 12) := box12112_5_gram356_run0Rows.map Grid.ofRows
private theorem box12112_5_gram356_run0_eq : (box12112_5_gram354_right.bind (run row12112Orientation.signs 32 0xb372b36272b1b2a1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130)) = box12112_5_gram356_run0 := by decide +kernel

private def box12112_5_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram356_run0.bind (run row12112Orientation.signs 4 0xb372b36272b1b2a1))).map Grid.toRows)
private def box12112_5_gram356_run32 : Option (Grid 12) := box12112_5_gram356_run32Rows.map Grid.ofRows
private theorem box12112_5_gram356_run32_eq : (box12112_5_gram356_run0.bind (run row12112Orientation.signs 4 0xb372b36272b1b2a1)) = box12112_5_gram356_run32 := by decide +kernel

private theorem box12112_5_gram356_run : box12112_5_gram354_right.bind (run row12112Orientation.signs 36 0xb372b36272b1b2a1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130) = box12112_5_gram356_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb372b36272b1b2a1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130 box12112_5_gram356_run0_eq (box12112_5_gram356_run32_eq)

def box12112_5_gram356 : Tree 12 := .close 36 0xb372b36272b1b2a1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130
private theorem box12112_5_gram356_checked : box12112_5_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram356_run (by decide +kernel)

def box12112_5_gram354 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285 2 3 (62161555991954) box12112_5_gram355 box12112_5_gram356
private theorem box12112_5_gram354_checked : box12112_5_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram354_run box12112_5_gram354_left_eq box12112_5_gram354_right_eq box12112_5_gram355_checked box12112_5_gram356_checked

def box12112_5_gram350 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-134169114948801) box12112_5_gram351 box12112_5_gram354
private theorem box12112_5_gram350_checked : box12112_5_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram350_run box12112_5_gram350_left_eq box12112_5_gram350_right_eq box12112_5_gram351_checked box12112_5_gram354_checked

private def box12112_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram349_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b06376836532))).map Grid.toRows)
private def box12112_5_gram357_run0 : Option (Grid 12) := box12112_5_gram357_run0Rows.map Grid.ofRows
private theorem box12112_5_gram357_run0_eq : (box12112_5_gram349_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b06376836532)) = box12112_5_gram357_run0 := by decide +kernel

private theorem box12112_5_gram357_run : box12112_5_gram349_right.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b06376836532) = box12112_5_gram357_run0 :=
  box12112_5_gram357_run0_eq

private def box12112_5_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram357_run0 0 0 2 8 (-134169114948801) false).map Grid.toRows)
private def box12112_5_gram357_left : Option (Grid 12) := box12112_5_gram357_leftRows.map Grid.ofRows
private theorem box12112_5_gram357_left_eq : splitChild? row12112Orientation.signs box12112_5_gram357_run0 0 0 2 8 (-134169114948801) false = box12112_5_gram357_left := by decide +kernel

private def box12112_5_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram357_run0 0 0 2 8 (-134169114948801) true).map Grid.toRows)
private def box12112_5_gram357_right : Option (Grid 12) := box12112_5_gram357_rightRows.map Grid.ofRows
private theorem box12112_5_gram357_right_eq : splitChild? row12112Orientation.signs box12112_5_gram357_run0 0 0 2 8 (-134169114948801) true = box12112_5_gram357_right := by decide +kernel

private def box12112_5_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram357_left.bind (run row12112Orientation.signs 19 0x728575b8b873b563b263b372b362b263b372b362b263b372b263b372b362b263b37272857283))).map Grid.toRows)
private def box12112_5_gram358_run0 : Option (Grid 12) := box12112_5_gram358_run0Rows.map Grid.ofRows
private theorem box12112_5_gram358_run0_eq : (box12112_5_gram357_left.bind (run row12112Orientation.signs 19 0x728575b8b873b563b263b372b362b263b372b362b263b372b263b372b362b263b37272857283)) = box12112_5_gram358_run0 := by decide +kernel

private theorem box12112_5_gram358_run : box12112_5_gram357_left.bind (run row12112Orientation.signs 19 0x728575b8b873b563b263b372b362b263b372b362b263b372b263b372b362b263b37272857283) = box12112_5_gram358_run0 :=
  box12112_5_gram358_run0_eq

private def box12112_5_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram358_run0 0 0 2 3 (62161555991954) false).map Grid.toRows)
private def box12112_5_gram358_left : Option (Grid 12) := box12112_5_gram358_leftRows.map Grid.ofRows
private theorem box12112_5_gram358_left_eq : splitChild? row12112Orientation.signs box12112_5_gram358_run0 0 0 2 3 (62161555991954) false = box12112_5_gram358_left := by decide +kernel

private def box12112_5_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_5_gram358_run0 0 0 2 3 (62161555991954) true).map Grid.toRows)
private def box12112_5_gram358_right : Option (Grid 12) := box12112_5_gram358_rightRows.map Grid.ofRows
private theorem box12112_5_gram358_right_eq : splitChild? row12112Orientation.signs box12112_5_gram358_run0 0 0 2 3 (62161555991954) true = box12112_5_gram358_right := by decide +kernel

private def box12112_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a194b583b873b5637563b263b372b3629162653271326132513292712130))).map Grid.toRows)
private def box12112_5_gram359_run0 : Option (Grid 12) := box12112_5_gram359_run0Rows.map Grid.ofRows
private theorem box12112_5_gram359_run0_eq : (box12112_5_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a194b583b873b5637563b263b372b3629162653271326132513292712130)) = box12112_5_gram359_run0 := by decide +kernel

private theorem box12112_5_gram359_run : box12112_5_gram358_left.bind (run row12112Orientation.signs 18 0x21b7b1a57285a194b583b873b5637563b263b372b3629162653271326132513292712130) = box12112_5_gram359_run0 :=
  box12112_5_gram359_run0_eq

def box12112_5_gram359 : Tree 12 := .close 18 0x21b7b1a57285a194b583b873b5637563b263b372b3629162653271326132513292712130
private theorem box12112_5_gram359_checked : box12112_5_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_5_gram359_run (by decide +kernel)

private def box12112_5_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram358_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b563756391628152653281326132513292712130))).map Grid.toRows)
private def box12112_5_gram360_run0 : Option (Grid 12) := box12112_5_gram360_run0Rows.map Grid.ofRows
private theorem box12112_5_gram360_run0_eq : (box12112_5_gram358_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b563756391628152653281326132513292712130)) = box12112_5_gram360_run0 := by decide +kernel

private theorem box12112_5_gram360_run : box12112_5_gram358_right.bind (run row12112Orientation.signs 17 0xb362b271b1a57285a19472837183b563756391628152653281326132513292712130) = box12112_5_gram360_run0 :=
  box12112_5_gram360_run0_eq

def box12112_5_gram360 : Tree 12 := .close 17 0xb362b271b1a57285a19472837183b563756391628152653281326132513292712130
private theorem box12112_5_gram360_checked : box12112_5_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram360_run (by decide +kernel)

def box12112_5_gram358 : Tree 12 := .split 19 0x728575b8b873b563b263b372b362b263b372b362b263b372b263b372b362b263b37272857283 2 3 (62161555991954) box12112_5_gram359 box12112_5_gram360
private theorem box12112_5_gram358_checked : box12112_5_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_5_gram358_run box12112_5_gram358_left_eq box12112_5_gram358_right_eq box12112_5_gram359_checked box12112_5_gram360_checked

private def box12112_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram357_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_5_gram361_run0 : Option (Grid 12) := box12112_5_gram361_run0Rows.map Grid.ofRows
private theorem box12112_5_gram361_run0_eq : (box12112_5_gram357_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372b362)) = box12112_5_gram361_run0 := by decide +kernel

private def box12112_5_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram361_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b263))).map Grid.toRows)
private def box12112_5_gram361_run32 : Option (Grid 12) := box12112_5_gram361_run32Rows.map Grid.ofRows
private theorem box12112_5_gram361_run32_eq : (box12112_5_gram361_run0.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b263)) = box12112_5_gram361_run32 := by decide +kernel

private def box12112_5_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_5_gram361_run32.bind (run row12112Orientation.signs 2 0xb1a4a194))).map Grid.toRows)
private def box12112_5_gram361_run64 : Option (Grid 12) := box12112_5_gram361_run64Rows.map Grid.ofRows
private theorem box12112_5_gram361_run64_eq : (box12112_5_gram361_run32.bind (run row12112Orientation.signs 2 0xb1a4a194)) = box12112_5_gram361_run64 := by decide +kernel

private theorem box12112_5_gram361_run : box12112_5_gram357_right.bind (run row12112Orientation.signs 66 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372b362) = box12112_5_gram361_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372b362 box12112_5_gram361_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b263 box12112_5_gram361_run32_eq (box12112_5_gram361_run64_eq))

def box12112_5_gram361 : Tree 12 := .close 66 0xb1a4a194b1729172a152b4327132a2b14391429793b642a5b1a57285a19472b37563b26376b2b372b17291729362a15271329271a2b8a8b5728572b3b873b5637563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372b362
private theorem box12112_5_gram361_checked : box12112_5_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_5_gram361_run (by decide +kernel)

def box12112_5_gram357 : Tree 12 := .split 25 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b362b263b372b362b12072857563b2637263b06376836532 2 8 (-134169114948801) box12112_5_gram358 box12112_5_gram361
private theorem box12112_5_gram357_checked : box12112_5_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram357_run box12112_5_gram357_left_eq box12112_5_gram357_right_eq box12112_5_gram358_checked box12112_5_gram361_checked

def box12112_5_gram349 : Tree 12 := .split 6 0x513251205063653260322130 3 6 (83995899554822) box12112_5_gram350 box12112_5_gram357
private theorem box12112_5_gram349_checked : box12112_5_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram349_run box12112_5_gram349_left_eq box12112_5_gram349_right_eq box12112_5_gram350_checked box12112_5_gram357_checked

def box12112_5_gram345 : Tree 12 := .split 1 0x6582 2 3 (46871255693952) box12112_5_gram346 box12112_5_gram349
private theorem box12112_5_gram345_checked : box12112_5_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram345_run box12112_5_gram345_left_eq box12112_5_gram345_right_eq box12112_5_gram346_checked box12112_5_gram349_checked

def box12112_5_gram333 : Tree 12 := .split 1 0x6130 2 8 (-157744806918971) box12112_5_gram334 box12112_5_gram345
theorem box12112_5_gram333_checked : box12112_5_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_5_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_5_gram333_run box12112_5_gram333_left_eq box12112_5_gram333_right_eq box12112_5_gram334_checked box12112_5_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
