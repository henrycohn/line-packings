module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram291_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_6_gram345_run0 : Option (Grid 12) := box12112_6_gram345_run0Rows.map Grid.ofRows
private theorem box12112_6_gram345_run0_eq : (box12112_6_gram291_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_6_gram345_run0 := by decide +kernel

private theorem box12112_6_gram345_run : box12112_6_gram291_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_6_gram345_run0 :=
  box12112_6_gram345_run0_eq

private def box12112_6_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram345_run0 0 0 2 8 (-158017747898744) false).map Grid.toRows)
private def box12112_6_gram345_left : Option (Grid 12) := box12112_6_gram345_leftRows.map Grid.ofRows
private theorem box12112_6_gram345_left_eq : splitChild? row12112Orientation.signs box12112_6_gram345_run0 0 0 2 8 (-158017747898744) false = box12112_6_gram345_left := by decide +kernel

private def box12112_6_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram345_run0 0 0 2 8 (-158017747898744) true).map Grid.toRows)
private def box12112_6_gram345_right : Option (Grid 12) := box12112_6_gram345_rightRows.map Grid.ofRows
private theorem box12112_6_gram345_right_eq : splitChild? row12112Orientation.signs box12112_6_gram345_run0 0 0 2 8 (-158017747898744) true = box12112_6_gram345_right := by decide +kernel

private def box12112_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram345_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_6_gram346_run0 : Option (Grid 12) := box12112_6_gram346_run0Rows.map Grid.ofRows
private theorem box12112_6_gram346_run0_eq : (box12112_6_gram345_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_6_gram346_run0 := by decide +kernel

private theorem box12112_6_gram346_run : box12112_6_gram345_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_6_gram346_run0 :=
  box12112_6_gram346_run0_eq

private def box12112_6_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram346_run0 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram346_left : Option (Grid 12) := box12112_6_gram346_leftRows.map Grid.ofRows
private theorem box12112_6_gram346_left_eq : splitChild? row12112Orientation.signs box12112_6_gram346_run0 0 0 2 3 (47158011418269) false = box12112_6_gram346_left := by decide +kernel

private def box12112_6_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram346_run0 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram346_right : Option (Grid 12) := box12112_6_gram346_rightRows.map Grid.ofRows
private theorem box12112_6_gram346_right_eq : splitChild? row12112Orientation.signs box12112_6_gram346_run0 0 0 2 3 (47158011418269) true = box12112_6_gram346_right := by decide +kernel

private def box12112_6_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram346_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130))).map Grid.toRows)
private def box12112_6_gram347_run0 : Option (Grid 12) := box12112_6_gram347_run0Rows.map Grid.ofRows
private theorem box12112_6_gram347_run0_eq : (box12112_6_gram346_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130)) = box12112_6_gram347_run0 := by decide +kernel

private theorem box12112_6_gram347_run : box12112_6_gram346_left.bind (run row12112Orientation.signs 6 0xb387b873b3627283b2632130) = box12112_6_gram347_run0 :=
  box12112_6_gram347_run0_eq

private def box12112_6_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram347_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram347_left : Option (Grid 12) := box12112_6_gram347_leftRows.map Grid.ofRows
private theorem box12112_6_gram347_left_eq : splitChild? row12112Orientation.signs box12112_6_gram347_run0 0 0 3 6 (84315997921454) false = box12112_6_gram347_left := by decide +kernel

private def box12112_6_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram347_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram347_right : Option (Grid 12) := box12112_6_gram347_rightRows.map Grid.ofRows
private theorem box12112_6_gram347_right_eq : splitChild? row12112Orientation.signs box12112_6_gram347_run0 0 0 3 6 (84315997921454) true = box12112_6_gram347_right := by decide +kernel

private def box12112_6_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram347_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b2637563b3877683b873b17365326132))).map Grid.toRows)
private def box12112_6_gram348_run0 : Option (Grid 12) := box12112_6_gram348_run0Rows.map Grid.ofRows
private theorem box12112_6_gram348_run0_eq : (box12112_6_gram347_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b2637563b3877683b873b17365326132)) = box12112_6_gram348_run0 := by decide +kernel

private theorem box12112_6_gram348_run : box12112_6_gram347_left.bind (run row12112Orientation.signs 13 0xb387b873b362b387b873b2637563b3877683b873b17365326132) = box12112_6_gram348_run0 :=
  box12112_6_gram348_run0_eq

private def box12112_6_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram348_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram348_left : Option (Grid 12) := box12112_6_gram348_leftRows.map Grid.ofRows
private theorem box12112_6_gram348_left_eq : splitChild? row12112Orientation.signs box12112_6_gram348_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram348_left := by decide +kernel

private def box12112_6_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram348_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram348_right : Option (Grid 12) := box12112_6_gram348_rightRows.map Grid.ofRows
private theorem box12112_6_gram348_right_eq : splitChild? row12112Orientation.signs box12112_6_gram348_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram348_right := by decide +kernel

private def box12112_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram348_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram349_run0 : Option (Grid 12) := box12112_6_gram349_run0Rows.map Grid.ofRows
private theorem box12112_6_gram349_run0_eq : (box12112_6_gram348_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram349_run0 := by decide +kernel

private theorem box12112_6_gram349_run : box12112_6_gram348_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram349_run0 :=
  box12112_6_gram349_run0_eq

def box12112_6_gram349 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram349_checked : box12112_6_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram349_run (by decide +kernel)

private def box12112_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram348_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_6_gram350_run0 : Option (Grid 12) := box12112_6_gram350_run0Rows.map Grid.ofRows
private theorem box12112_6_gram350_run0_eq : (box12112_6_gram348_right.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263)) = box12112_6_gram350_run0 := by decide +kernel

private def box12112_6_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram350_run0.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362))).map Grid.toRows)
private def box12112_6_gram350_run32 : Option (Grid 12) := box12112_6_gram350_run32Rows.map Grid.ofRows
private theorem box12112_6_gram350_run32_eq : (box12112_6_gram350_run0.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362)) = box12112_6_gram350_run32 := by decide +kernel

private def box12112_6_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram350_run32.bind (run row12112Orientation.signs 15 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263))).map Grid.toRows)
private def box12112_6_gram350_run64 : Option (Grid 12) := box12112_6_gram350_run64Rows.map Grid.ofRows
private theorem box12112_6_gram350_run64_eq : (box12112_6_gram350_run32.bind (run row12112Orientation.signs 15 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263)) = box12112_6_gram350_run64 := by decide +kernel

private theorem box12112_6_gram350_run : box12112_6_gram348_right.bind (run row12112Orientation.signs 79 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263) = box12112_6_gram350_run64 :=
  run_from_eq row12112Orientation.signs 32 47 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263 box12112_6_gram350_run0_eq (run_from_eq row12112Orientation.signs 32 15 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362 box12112_6_gram350_run32_eq (box12112_6_gram350_run64_eq))

private def box12112_6_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram350_run64 0 0 2 3 (31993138287455) false).map Grid.toRows)
private def box12112_6_gram350_left : Option (Grid 12) := box12112_6_gram350_leftRows.map Grid.ofRows
private theorem box12112_6_gram350_left_eq : splitChild? row12112Orientation.signs box12112_6_gram350_run64 0 0 2 3 (31993138287455) false = box12112_6_gram350_left := by decide +kernel

private def box12112_6_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram350_run64 0 0 2 3 (31993138287455) true).map Grid.toRows)
private def box12112_6_gram350_right : Option (Grid 12) := box12112_6_gram350_rightRows.map Grid.ofRows
private theorem box12112_6_gram350_right_eq : splitChild? row12112Orientation.signs box12112_6_gram350_run64 0 0 2 3 (31993138287455) true = box12112_6_gram350_right := by decide +kernel

private def box12112_6_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram350_left.bind (run row12112Orientation.signs 32 0x51a6a176a7b5a6b5a6b375b365b3b583b87376b2b372b362a352a632b53265325132a3b853b8a2b8a3b7728575b372b3b583b873b5637563b26376b2b372b36265326132a7212130))).map Grid.toRows)
private def box12112_6_gram351_run0 : Option (Grid 12) := box12112_6_gram351_run0Rows.map Grid.ofRows
private theorem box12112_6_gram351_run0_eq : (box12112_6_gram350_left.bind (run row12112Orientation.signs 32 0x51a6a176a7b5a6b5a6b375b365b3b583b87376b2b372b362a352a632b53265325132a3b853b8a2b8a3b7728575b372b3b583b873b5637563b26376b2b372b36265326132a7212130)) = box12112_6_gram351_run0 := by decide +kernel

private def box12112_6_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram351_run0.bind (run row12112Orientation.signs 4 0x51a6a176a7b5a6b5))).map Grid.toRows)
private def box12112_6_gram351_run32 : Option (Grid 12) := box12112_6_gram351_run32Rows.map Grid.ofRows
private theorem box12112_6_gram351_run32_eq : (box12112_6_gram351_run0.bind (run row12112Orientation.signs 4 0x51a6a176a7b5a6b5)) = box12112_6_gram351_run32 := by decide +kernel

private theorem box12112_6_gram351_run : box12112_6_gram350_left.bind (run row12112Orientation.signs 36 0x51a6a176a7b5a6b5a6b375b365b3b583b87376b2b372b362a352a632b53265325132a3b853b8a2b8a3b7728575b372b3b583b873b5637563b26376b2b372b36265326132a7212130) = box12112_6_gram351_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51a6a176a7b5a6b5a6b375b365b3b583b87376b2b372b362a352a632b53265325132a3b853b8a2b8a3b7728575b372b3b583b873b5637563b26376b2b372b36265326132a7212130 box12112_6_gram351_run0_eq (box12112_6_gram351_run32_eq)

def box12112_6_gram351 : Tree 12 := .close 36 0x51a6a176a7b5a6b5a6b375b365b3b583b87376b2b372b362a352a632b53265325132a3b853b8a2b8a3b7728575b372b3b583b873b5637563b26376b2b372b36265326132a7212130
private theorem box12112_6_gram351_checked : box12112_6_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram351_run (by decide +kernel)

private def box12112_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram350_right.bind (run row12112Orientation.signs 23 0x21a5a1949172a1527132a2b1b1a57285a1947283b5637563b26376b2b3729172b362a1526532b132713251322130))).map Grid.toRows)
private def box12112_6_gram352_run0 : Option (Grid 12) := box12112_6_gram352_run0Rows.map Grid.ofRows
private theorem box12112_6_gram352_run0_eq : (box12112_6_gram350_right.bind (run row12112Orientation.signs 23 0x21a5a1949172a1527132a2b1b1a57285a1947283b5637563b26376b2b3729172b362a1526532b132713251322130)) = box12112_6_gram352_run0 := by decide +kernel

private theorem box12112_6_gram352_run : box12112_6_gram350_right.bind (run row12112Orientation.signs 23 0x21a5a1949172a1527132a2b1b1a57285a1947283b5637563b26376b2b3729172b362a1526532b132713251322130) = box12112_6_gram352_run0 :=
  box12112_6_gram352_run0_eq

def box12112_6_gram352 : Tree 12 := .close 23 0x21a5a1949172a1527132a2b1b1a57285a1947283b5637563b26376b2b3729172b362a1526532b132713251322130
private theorem box12112_6_gram352_checked : box12112_6_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram352_run (by decide +kernel)

def box12112_6_gram350 : Tree 12 := .split 79 0xa2b8a8b5a285728572b3b873b5637563b263b372b362728576b37563b263516351b2b372b132728576b3b5637563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b5637563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b362b263b372b3627285b263 2 3 (31993138287455) box12112_6_gram351 box12112_6_gram352
private theorem box12112_6_gram350_checked : box12112_6_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram350_run box12112_6_gram350_left_eq box12112_6_gram350_right_eq box12112_6_gram351_checked box12112_6_gram352_checked

def box12112_6_gram348 : Tree 12 := .split 13 0xb387b873b362b387b873b2637563b3877683b873b17365326132 2 8 (-181549328355761) box12112_6_gram349 box12112_6_gram350
private theorem box12112_6_gram348_checked : box12112_6_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram348_run box12112_6_gram348_left_eq box12112_6_gram348_right_eq box12112_6_gram349_checked box12112_6_gram350_checked

private def box12112_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram347_right.bind (run row12112Orientation.signs 31 0x53b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b387b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_6_gram353_run0 : Option (Grid 12) := box12112_6_gram353_run0Rows.map Grid.ofRows
private theorem box12112_6_gram353_run0_eq : (box12112_6_gram347_right.bind (run row12112Orientation.signs 31 0x53b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b387b873b362b387b873b263b362)) = box12112_6_gram353_run0 := by decide +kernel

private theorem box12112_6_gram353_run : box12112_6_gram347_right.bind (run row12112Orientation.signs 31 0x53b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b387b873b362b387b873b263b362) = box12112_6_gram353_run0 :=
  box12112_6_gram353_run0_eq

private def box12112_6_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram353_run0 0 0 2 8 (-181549328355761) false).map Grid.toRows)
private def box12112_6_gram353_left : Option (Grid 12) := box12112_6_gram353_leftRows.map Grid.ofRows
private theorem box12112_6_gram353_left_eq : splitChild? row12112Orientation.signs box12112_6_gram353_run0 0 0 2 8 (-181549328355761) false = box12112_6_gram353_left := by decide +kernel

private def box12112_6_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram353_run0 0 0 2 8 (-181549328355761) true).map Grid.toRows)
private def box12112_6_gram353_right : Option (Grid 12) := box12112_6_gram353_rightRows.map Grid.ofRows
private theorem box12112_6_gram353_right_eq : splitChild? row12112Orientation.signs box12112_6_gram353_run0 0 0 2 8 (-181549328355761) true = box12112_6_gram353_right := by decide +kernel

private def box12112_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram353_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_6_gram354_run0 : Option (Grid 12) := box12112_6_gram354_run0Rows.map Grid.ofRows
private theorem box12112_6_gram354_run0_eq : (box12112_6_gram353_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_6_gram354_run0 := by decide +kernel

private theorem box12112_6_gram354_run : box12112_6_gram353_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_6_gram354_run0 :=
  box12112_6_gram354_run0_eq

def box12112_6_gram354 : Tree 12 := .close 1 0x8120
private theorem box12112_6_gram354_checked : box12112_6_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram354_run (by decide +kernel)

private def box12112_6_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram353_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b563b372b36253b87285b5637563b263b3626532))).map Grid.toRows)
private def box12112_6_gram355_run0 : Option (Grid 12) := box12112_6_gram355_run0Rows.map Grid.ofRows
private theorem box12112_6_gram355_run0_eq : (box12112_6_gram353_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b563b372b36253b87285b5637563b263b3626532)) = box12112_6_gram355_run0 := by decide +kernel

private theorem box12112_6_gram355_run : box12112_6_gram353_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b563b372b36253b87285b5637563b263b3626532) = box12112_6_gram355_run0 :=
  box12112_6_gram355_run0_eq

def box12112_6_gram355 : Tree 12 := .close 14 0x32b6b285b583b873b563b372b36253b87285b5637563b263b3626532
private theorem box12112_6_gram355_checked : box12112_6_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram355_run (by decide +kernel)

def box12112_6_gram353 : Tree 12 := .split 31 0x53b8b38776b3b873b563b263b362653253b8b387b873b563b263b36253b8b387b873b563b263b3626532b387b873b263b387b873b362b387b873b263b362 2 8 (-181549328355761) box12112_6_gram354 box12112_6_gram355
private theorem box12112_6_gram353_checked : box12112_6_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram353_run box12112_6_gram353_left_eq box12112_6_gram353_right_eq box12112_6_gram354_checked box12112_6_gram355_checked

def box12112_6_gram347 : Tree 12 := .split 6 0xb387b873b3627283b2632130 3 6 (84315997921454) box12112_6_gram348 box12112_6_gram353
private theorem box12112_6_gram347_checked : box12112_6_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram347_run box12112_6_gram347_left_eq box12112_6_gram347_right_eq box12112_6_gram348_checked box12112_6_gram353_checked

private def box12112_6_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram346_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_6_gram356_run0 : Option (Grid 12) := box12112_6_gram356_run0Rows.map Grid.ofRows
private theorem box12112_6_gram356_run0_eq : (box12112_6_gram346_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_6_gram356_run0 := by decide +kernel

private theorem box12112_6_gram356_run : box12112_6_gram346_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_6_gram356_run0 :=
  box12112_6_gram356_run0_eq

def box12112_6_gram356 : Tree 12 := .close 1 0x8032
private theorem box12112_6_gram356_checked : box12112_6_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram356_run (by decide +kernel)

def box12112_6_gram346 : Tree 12 := .split 1 0x8652 2 3 (47158011418269) box12112_6_gram347 box12112_6_gram356
private theorem box12112_6_gram346_checked : box12112_6_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram346_run box12112_6_gram346_left_eq box12112_6_gram346_right_eq box12112_6_gram347_checked box12112_6_gram356_checked

private def box12112_6_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram345_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_6_gram357_run0 : Option (Grid 12) := box12112_6_gram357_run0Rows.map Grid.ofRows
private theorem box12112_6_gram357_run0_eq : (box12112_6_gram345_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_6_gram357_run0 := by decide +kernel

private theorem box12112_6_gram357_run : box12112_6_gram345_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_6_gram357_run0 :=
  box12112_6_gram357_run0_eq

private def box12112_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram357_run0 0 0 2 3 (47158011418269) false).map Grid.toRows)
private def box12112_6_gram357_left : Option (Grid 12) := box12112_6_gram357_leftRows.map Grid.ofRows
private theorem box12112_6_gram357_left_eq : splitChild? row12112Orientation.signs box12112_6_gram357_run0 0 0 2 3 (47158011418269) false = box12112_6_gram357_left := by decide +kernel

private def box12112_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram357_run0 0 0 2 3 (47158011418269) true).map Grid.toRows)
private def box12112_6_gram357_right : Option (Grid 12) := box12112_6_gram357_rightRows.map Grid.ofRows
private theorem box12112_6_gram357_right_eq : splitChild? row12112Orientation.signs box12112_6_gram357_run0 0 0 2 3 (47158011418269) true = box12112_6_gram357_right := by decide +kernel

private def box12112_6_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram357_left.bind (run row12112Orientation.signs 11 0xb387b873b362b387b873b263b387b873b362b2632130))).map Grid.toRows)
private def box12112_6_gram358_run0 : Option (Grid 12) := box12112_6_gram358_run0Rows.map Grid.ofRows
private theorem box12112_6_gram358_run0_eq : (box12112_6_gram357_left.bind (run row12112Orientation.signs 11 0xb387b873b362b387b873b263b387b873b362b2632130)) = box12112_6_gram358_run0 := by decide +kernel

private theorem box12112_6_gram358_run : box12112_6_gram357_left.bind (run row12112Orientation.signs 11 0xb387b873b362b387b873b263b387b873b362b2632130) = box12112_6_gram358_run0 :=
  box12112_6_gram358_run0_eq

private def box12112_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram358_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram358_left : Option (Grid 12) := box12112_6_gram358_leftRows.map Grid.ofRows
private theorem box12112_6_gram358_left_eq : splitChild? row12112Orientation.signs box12112_6_gram358_run0 0 0 3 6 (84315997921454) false = box12112_6_gram358_left := by decide +kernel

private def box12112_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram358_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram358_right : Option (Grid 12) := box12112_6_gram358_rightRows.map Grid.ofRows
private theorem box12112_6_gram358_right_eq : splitChild? row12112Orientation.signs box12112_6_gram358_run0 0 0 3 6 (84315997921454) true = box12112_6_gram358_right := by decide +kernel

private def box12112_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram358_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372b362728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b362b132b263b37272857563b2637263b37272857683b1737563b26372636532))).map Grid.toRows)
private def box12112_6_gram359_run0 : Option (Grid 12) := box12112_6_gram359_run0Rows.map Grid.ofRows
private theorem box12112_6_gram359_run0_eq : (box12112_6_gram358_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372b362728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b362b132b263b37272857563b2637263b37272857683b1737563b26372636532)) = box12112_6_gram359_run0 := by decide +kernel

private def box12112_6_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram359_run0.bind (run row12112Orientation.signs 22 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372))).map Grid.toRows)
private def box12112_6_gram359_run32 : Option (Grid 12) := box12112_6_gram359_run32Rows.map Grid.ofRows
private theorem box12112_6_gram359_run32_eq : (box12112_6_gram359_run0.bind (run row12112Orientation.signs 22 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372)) = box12112_6_gram359_run32 := by decide +kernel

private theorem box12112_6_gram359_run : box12112_6_gram358_left.bind (run row12112Orientation.signs 54 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372b362728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b362b132b263b37272857563b2637263b37272857683b1737563b26372636532) = box12112_6_gram359_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372b362728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b362b132b263b37272857563b2637263b37272857683b1737563b26372636532 box12112_6_gram359_run0_eq (box12112_6_gram359_run32_eq)

def box12112_6_gram359 : Tree 12 := .close 54 0x21a5a1949172a1525132213053b8a2b832b6a8b5b873b563b372728582b372b3b8737563b263726351b2b372b362728576b382b3b2637263b372b36275b8728576b382b3b873b563b263b372b362b132b263b37272857563b2637263b37272857683b1737563b26372636532
private theorem box12112_6_gram359_checked : box12112_6_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram359_run (by decide +kernel)

private def box12112_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram358_right.bind (run row12112Orientation.signs 25 0x326565b3b583b873b372b36253b832b7728582b372b3b873b5637563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_6_gram360_run0 : Option (Grid 12) := box12112_6_gram360_run0Rows.map Grid.ofRows
private theorem box12112_6_gram360_run0_eq : (box12112_6_gram358_right.bind (run row12112Orientation.signs 25 0x326565b3b583b873b372b36253b832b7728582b372b3b873b5637563b2637263b372b362728576837563b2637263b3626532)) = box12112_6_gram360_run0 := by decide +kernel

private theorem box12112_6_gram360_run : box12112_6_gram358_right.bind (run row12112Orientation.signs 25 0x326565b3b583b873b372b36253b832b7728582b372b3b873b5637563b2637263b372b362728576837563b2637263b3626532) = box12112_6_gram360_run0 :=
  box12112_6_gram360_run0_eq

def box12112_6_gram360 : Tree 12 := .close 25 0x326565b3b583b873b372b36253b832b7728582b372b3b873b5637563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_6_gram360_checked : box12112_6_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram360_run (by decide +kernel)

def box12112_6_gram358 : Tree 12 := .split 11 0xb387b873b362b387b873b263b387b873b362b2632130 3 6 (84315997921454) box12112_6_gram359 box12112_6_gram360
private theorem box12112_6_gram358_checked : box12112_6_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram358_run box12112_6_gram358_left_eq box12112_6_gram358_right_eq box12112_6_gram359_checked box12112_6_gram360_checked

private def box12112_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram357_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_6_gram361_run0 : Option (Grid 12) := box12112_6_gram361_run0Rows.map Grid.ofRows
private theorem box12112_6_gram361_run0_eq : (box12112_6_gram357_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_6_gram361_run0 := by decide +kernel

private theorem box12112_6_gram361_run : box12112_6_gram357_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_6_gram361_run0 :=
  box12112_6_gram361_run0_eq

private def box12112_6_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram361_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram361_left : Option (Grid 12) := box12112_6_gram361_leftRows.map Grid.ofRows
private theorem box12112_6_gram361_left_eq : splitChild? row12112Orientation.signs box12112_6_gram361_run0 0 0 3 6 (84315997921454) false = box12112_6_gram361_left := by decide +kernel

private def box12112_6_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram361_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram361_right : Option (Grid 12) := box12112_6_gram361_rightRows.map Grid.ofRows
private theorem box12112_6_gram361_right_eq : splitChild? row12112Orientation.signs box12112_6_gram361_run0 0 0 3 6 (84315997921454) true = box12112_6_gram361_right := by decide +kernel

private def box12112_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram361_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132))).map Grid.toRows)
private def box12112_6_gram362_run0 : Option (Grid 12) := box12112_6_gram362_run0Rows.map Grid.ofRows
private theorem box12112_6_gram362_run0_eq : (box12112_6_gram361_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132)) = box12112_6_gram362_run0 := by decide +kernel

private theorem box12112_6_gram362_run : box12112_6_gram361_left.bind (run row12112Orientation.signs 7 0x7563726351327683516265326132) = box12112_6_gram362_run0 :=
  box12112_6_gram362_run0_eq

private def box12112_6_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram362_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram362_left : Option (Grid 12) := box12112_6_gram362_leftRows.map Grid.ofRows
private theorem box12112_6_gram362_left_eq : splitChild? row12112Orientation.signs box12112_6_gram362_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram362_left := by decide +kernel

private def box12112_6_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram362_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram362_right : Option (Grid 12) := box12112_6_gram362_rightRows.map Grid.ofRows
private theorem box12112_6_gram362_right_eq : splitChild? row12112Orientation.signs box12112_6_gram362_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram362_right := by decide +kernel

private def box12112_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram362_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b3727521b263b3727285b263b372b16275217285b2637283))).map Grid.toRows)
private def box12112_6_gram363_run0 : Option (Grid 12) := box12112_6_gram363_run0Rows.map Grid.ofRows
private theorem box12112_6_gram363_run0_eq : (box12112_6_gram362_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b3727521b263b3727285b263b372b16275217285b2637283)) = box12112_6_gram363_run0 := by decide +kernel

private theorem box12112_6_gram363_run : box12112_6_gram362_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b3727521b263b3727285b263b372b16275217285b2637283) = box12112_6_gram363_run0 :=
  box12112_6_gram363_run0_eq

private def box12112_6_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram363_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram363_left : Option (Grid 12) := box12112_6_gram363_leftRows.map Grid.ofRows
private theorem box12112_6_gram363_left_eq : splitChild? row12112Orientation.signs box12112_6_gram363_run0 0 0 2 3 (62322884549082) false = box12112_6_gram363_left := by decide +kernel

private def box12112_6_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram363_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram363_right : Option (Grid 12) := box12112_6_gram363_rightRows.map Grid.ofRows
private theorem box12112_6_gram363_right_eq : splitChild? row12112Orientation.signs box12112_6_gram363_run0 0 0 2 3 (62322884549082) true = box12112_6_gram363_right := by decide +kernel

private def box12112_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram363_left.bind (run row12112Orientation.signs 25 0xb1a5b583b1835183b8738173b56371b2b372b321b1a57285a1947283b563b263b37291627532653281326132513292712130))).map Grid.toRows)
private def box12112_6_gram364_run0 : Option (Grid 12) := box12112_6_gram364_run0Rows.map Grid.ofRows
private theorem box12112_6_gram364_run0_eq : (box12112_6_gram363_left.bind (run row12112Orientation.signs 25 0xb1a5b583b1835183b8738173b56371b2b372b321b1a57285a1947283b563b263b37291627532653281326132513292712130)) = box12112_6_gram364_run0 := by decide +kernel

private theorem box12112_6_gram364_run : box12112_6_gram363_left.bind (run row12112Orientation.signs 25 0xb1a5b583b1835183b8738173b56371b2b372b321b1a57285a1947283b563b263b37291627532653281326132513292712130) = box12112_6_gram364_run0 :=
  box12112_6_gram364_run0_eq

def box12112_6_gram364 : Tree 12 := .close 25 0xb1a5b583b1835183b8738173b56371b2b372b321b1a57285a1947283b563b263b37291627532653281326132513292712130
private theorem box12112_6_gram364_checked : box12112_6_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram364_run (by decide +kernel)

private def box12112_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram363_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a57285a1947183b563b263b372b1729162815275326532813261325132927175212130))).map Grid.toRows)
private def box12112_6_gram365_run0 : Option (Grid 12) := box12112_6_gram365_run0Rows.map Grid.ofRows
private theorem box12112_6_gram365_run0_eq : (box12112_6_gram363_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a57285a1947183b563b263b372b1729162815275326532813261325132927175212130)) = box12112_6_gram365_run0 := by decide +kernel

private theorem box12112_6_gram365_run : box12112_6_gram363_right.bind (run row12112Orientation.signs 29 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a57285a1947183b563b263b372b1729162815275326532813261325132927175212130) = box12112_6_gram365_run0 :=
  box12112_6_gram365_run0_eq

def box12112_6_gram365 : Tree 12 := .close 29 0x51bab1a5b563a1b2b372b172a152a2b172b1a251b321b1a57285a1947183b563b263b372b1729162815275326532813261325132927175212130
private theorem box12112_6_gram365_checked : box12112_6_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram365_run (by decide +kernel)

def box12112_6_gram363 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b3727521b263b3727285b263b372b16275217285b2637283 2 3 (62322884549082) box12112_6_gram364 box12112_6_gram365
private theorem box12112_6_gram363_checked : box12112_6_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram363_run box12112_6_gram363_left_eq box12112_6_gram363_right_eq box12112_6_gram364_checked box12112_6_gram365_checked

private def box12112_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram362_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_6_gram366_run0 : Option (Grid 12) := box12112_6_gram366_run0Rows.map Grid.ofRows
private theorem box12112_6_gram366_run0_eq : (box12112_6_gram362_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b372b2637285)) = box12112_6_gram366_run0 := by decide +kernel

private theorem box12112_6_gram366_run : box12112_6_gram362_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b372b2637285) = box12112_6_gram366_run0 :=
  box12112_6_gram366_run0_eq

private def box12112_6_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram366_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram366_left : Option (Grid 12) := box12112_6_gram366_leftRows.map Grid.ofRows
private theorem box12112_6_gram366_left_eq : splitChild? row12112Orientation.signs box12112_6_gram366_run0 0 0 2 3 (62322884549082) false = box12112_6_gram366_left := by decide +kernel

private def box12112_6_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram366_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram366_right : Option (Grid 12) := box12112_6_gram366_rightRows.map Grid.ofRows
private theorem box12112_6_gram366_right_eq : splitChild? row12112Orientation.signs box12112_6_gram366_run0 0 0 2 3 (62322884549082) true = box12112_6_gram366_right := by decide +kernel

private def box12112_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram366_left.bind (run row12112Orientation.signs 16 0xb273b263b372b321b1a5a1947283b563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_6_gram367_run0 : Option (Grid 12) := box12112_6_gram367_run0Rows.map Grid.ofRows
private theorem box12112_6_gram367_run0_eq : (box12112_6_gram366_left.bind (run row12112Orientation.signs 16 0xb273b263b372b321b1a5a1947283b563b263b372916265326132513292712130)) = box12112_6_gram367_run0 := by decide +kernel

private theorem box12112_6_gram367_run : box12112_6_gram366_left.bind (run row12112Orientation.signs 16 0xb273b263b372b321b1a5a1947283b563b263b372916265326132513292712130) = box12112_6_gram367_run0 :=
  box12112_6_gram367_run0_eq

def box12112_6_gram367 : Tree 12 := .close 16 0xb273b263b372b321b1a5a1947283b563b263b372916265326132513292712130
private theorem box12112_6_gram367_checked : box12112_6_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram367_run (by decide +kernel)

private def box12112_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram366_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_6_gram368_run0 : Option (Grid 12) := box12112_6_gram368_run0Rows.map Grid.ofRows
private theorem box12112_6_gram368_run0_eq : (box12112_6_gram366_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130)) = box12112_6_gram368_run0 := by decide +kernel

private def box12112_6_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram368_run0.bind (run row12112Orientation.signs 2 0xb1a2a152))).map Grid.toRows)
private def box12112_6_gram368_run32 : Option (Grid 12) := box12112_6_gram368_run32Rows.map Grid.ofRows
private theorem box12112_6_gram368_run32_eq : (box12112_6_gram368_run0.bind (run row12112Orientation.signs 2 0xb1a2a152)) = box12112_6_gram368_run32 := by decide +kernel

private theorem box12112_6_gram368_run : box12112_6_gram366_right.bind (run row12112Orientation.signs 34 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130) = box12112_6_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130 box12112_6_gram368_run0_eq (box12112_6_gram368_run32_eq)

def box12112_6_gram368 : Tree 12 := .close 34 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b1727521b321b1a57285a1947283b5637563b263b372916265326132513292712130
private theorem box12112_6_gram368_checked : box12112_6_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram368_run (by decide +kernel)

def box12112_6_gram366 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b372b2637285 2 3 (62322884549082) box12112_6_gram367 box12112_6_gram368
private theorem box12112_6_gram366_checked : box12112_6_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram366_run box12112_6_gram366_left_eq box12112_6_gram366_right_eq box12112_6_gram367_checked box12112_6_gram368_checked

def box12112_6_gram362 : Tree 12 := .split 7 0x7563726351327683516265326132 2 8 (-134486167441727) box12112_6_gram363 box12112_6_gram366
private theorem box12112_6_gram362_checked : box12112_6_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram362_run box12112_6_gram362_left_eq box12112_6_gram362_right_eq box12112_6_gram363_checked box12112_6_gram366_checked

private def box12112_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram361_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b12072857563b2637263b063513276835162653261326032))).map Grid.toRows)
private def box12112_6_gram369_run0 : Option (Grid 12) := box12112_6_gram369_run0Rows.map Grid.ofRows
private theorem box12112_6_gram369_run0_eq : (box12112_6_gram361_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b12072857563b2637263b063513276835162653261326032)) = box12112_6_gram369_run0 := by decide +kernel

private theorem box12112_6_gram369_run : box12112_6_gram361_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b372b12072857563b2637263b063513276835162653261326032) = box12112_6_gram369_run0 :=
  box12112_6_gram369_run0_eq

private def box12112_6_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram369_run0 0 0 2 8 (-134486167441727) false).map Grid.toRows)
private def box12112_6_gram369_left : Option (Grid 12) := box12112_6_gram369_leftRows.map Grid.ofRows
private theorem box12112_6_gram369_left_eq : splitChild? row12112Orientation.signs box12112_6_gram369_run0 0 0 2 8 (-134486167441727) false = box12112_6_gram369_left := by decide +kernel

private def box12112_6_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram369_run0 0 0 2 8 (-134486167441727) true).map Grid.toRows)
private def box12112_6_gram369_right : Option (Grid 12) := box12112_6_gram369_rightRows.map Grid.ofRows
private theorem box12112_6_gram369_right_eq : splitChild? row12112Orientation.signs box12112_6_gram369_run0 0 0 2 8 (-134486167441727) true = box12112_6_gram369_right := by decide +kernel

private def box12112_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram369_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b37272857283b263b372))).map Grid.toRows)
private def box12112_6_gram370_run0 : Option (Grid 12) := box12112_6_gram370_run0Rows.map Grid.ofRows
private theorem box12112_6_gram370_run0_eq : (box12112_6_gram369_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b37272857283b263b372)) = box12112_6_gram370_run0 := by decide +kernel

private theorem box12112_6_gram370_run : box12112_6_gram369_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b362b263b37272857283b263b372) = box12112_6_gram370_run0 :=
  box12112_6_gram370_run0_eq

private def box12112_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram370_run0 0 0 2 3 (62322884549082) false).map Grid.toRows)
private def box12112_6_gram370_left : Option (Grid 12) := box12112_6_gram370_leftRows.map Grid.ofRows
private theorem box12112_6_gram370_left_eq : splitChild? row12112Orientation.signs box12112_6_gram370_run0 0 0 2 3 (62322884549082) false = box12112_6_gram370_left := by decide +kernel

private def box12112_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram370_run0 0 0 2 3 (62322884549082) true).map Grid.toRows)
private def box12112_6_gram370_right : Option (Grid 12) := box12112_6_gram370_rightRows.map Grid.ofRows
private theorem box12112_6_gram370_right_eq : splitChild? row12112Orientation.signs box12112_6_gram370_run0 0 0 2 3 (62322884549082) true = box12112_6_gram370_right := by decide +kernel

private def box12112_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram370_left.bind (run row12112Orientation.signs 18 0x532151ba53b8b1a5a194b583b873b563b372b172b3629162653271326132513292712130))).map Grid.toRows)
private def box12112_6_gram371_run0 : Option (Grid 12) := box12112_6_gram371_run0Rows.map Grid.ofRows
private theorem box12112_6_gram371_run0_eq : (box12112_6_gram370_left.bind (run row12112Orientation.signs 18 0x532151ba53b8b1a5a194b583b873b563b372b172b3629162653271326132513292712130)) = box12112_6_gram371_run0 := by decide +kernel

private theorem box12112_6_gram371_run : box12112_6_gram370_left.bind (run row12112Orientation.signs 18 0x532151ba53b8b1a5a194b583b873b563b372b172b3629162653271326132513292712130) = box12112_6_gram371_run0 :=
  box12112_6_gram371_run0_eq

def box12112_6_gram371 : Tree 12 := .close 18 0x532151ba53b8b1a5a194b583b873b563b372b172b3629162653271326132513292712130
private theorem box12112_6_gram371_checked : box12112_6_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram371_run (by decide +kernel)

private def box12112_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram370_right.bind (run row12112Orientation.signs 19 0xb1a2b172a152a2b1a251b1a5a19472837183b563b263b1729162815281326132513292712130))).map Grid.toRows)
private def box12112_6_gram372_run0 : Option (Grid 12) := box12112_6_gram372_run0Rows.map Grid.ofRows
private theorem box12112_6_gram372_run0_eq : (box12112_6_gram370_right.bind (run row12112Orientation.signs 19 0xb1a2b172a152a2b1a251b1a5a19472837183b563b263b1729162815281326132513292712130)) = box12112_6_gram372_run0 := by decide +kernel

private theorem box12112_6_gram372_run : box12112_6_gram370_right.bind (run row12112Orientation.signs 19 0xb1a2b172a152a2b1a251b1a5a19472837183b563b263b1729162815281326132513292712130) = box12112_6_gram372_run0 :=
  box12112_6_gram372_run0_eq

def box12112_6_gram372 : Tree 12 := .close 19 0xb1a2b172a152a2b1a251b1a5a19472837183b563b263b1729162815281326132513292712130
private theorem box12112_6_gram372_checked : box12112_6_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram372_run (by decide +kernel)

def box12112_6_gram370 : Tree 12 := .split 11 0xb263b372b263b372b362b263b37272857283b263b372 2 3 (62322884549082) box12112_6_gram371 box12112_6_gram372
private theorem box12112_6_gram370_checked : box12112_6_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram370_run box12112_6_gram370_left_eq box12112_6_gram370_right_eq box12112_6_gram371_checked box12112_6_gram372_checked

private def box12112_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram369_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b263b372))).map Grid.toRows)
private def box12112_6_gram373_run0 : Option (Grid 12) := box12112_6_gram373_run0Rows.map Grid.ofRows
private theorem box12112_6_gram373_run0_eq : (box12112_6_gram369_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b263b372)) = box12112_6_gram373_run0 := by decide +kernel

private def box12112_6_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram373_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b263))).map Grid.toRows)
private def box12112_6_gram373_run32 : Option (Grid 12) := box12112_6_gram373_run32Rows.map Grid.ofRows
private theorem box12112_6_gram373_run32_eq : (box12112_6_gram373_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b263)) = box12112_6_gram373_run32 := by decide +kernel

private def box12112_6_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram373_run32.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251))).map Grid.toRows)
private def box12112_6_gram373_run64 : Option (Grid 12) := box12112_6_gram373_run64Rows.map Grid.ofRows
private theorem box12112_6_gram373_run64_eq : (box12112_6_gram373_run32.bind (run row12112Orientation.signs 4 0xb1a2a152a2b1a251)) = box12112_6_gram373_run64 := by decide +kernel

private theorem box12112_6_gram373_run : box12112_6_gram369_right.bind (run row12112Orientation.signs 68 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b263b372) = box12112_6_gram373_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b263b372 box12112_6_gram373_run0_eq (run_from_eq row12112Orientation.signs 32 4 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b263 box12112_6_gram373_run32_eq (box12112_6_gram373_run64_eq))

def box12112_6_gram373 : Tree 12 := .close 68 0xb1a2a152a2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a2b8a8b5728572b3b8737563b263b372b362728576b37563b2637263b372b362728576b3b2637263b372b36275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b372b362b263b372b3627285b263b372
private theorem box12112_6_gram373_checked : box12112_6_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram373_run (by decide +kernel)

def box12112_6_gram369 : Tree 12 := .split 22 0xb263b372b362b263b372b263b372b362b263b372b12072857563b2637263b063513276835162653261326032 2 8 (-134486167441727) box12112_6_gram370 box12112_6_gram373
private theorem box12112_6_gram369_checked : box12112_6_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram369_run box12112_6_gram369_left_eq box12112_6_gram369_right_eq box12112_6_gram370_checked box12112_6_gram373_checked

def box12112_6_gram361 : Tree 12 := .split 1 0x2130 3 6 (84315997921454) box12112_6_gram362 box12112_6_gram369
private theorem box12112_6_gram361_checked : box12112_6_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram361_run box12112_6_gram361_left_eq box12112_6_gram361_right_eq box12112_6_gram362_checked box12112_6_gram369_checked

def box12112_6_gram357 : Tree 12 := .split 1 0x6582 2 3 (47158011418269) box12112_6_gram358 box12112_6_gram361
private theorem box12112_6_gram357_checked : box12112_6_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram357_run box12112_6_gram357_left_eq box12112_6_gram357_right_eq box12112_6_gram358_checked box12112_6_gram361_checked

def box12112_6_gram345 : Tree 12 := .split 1 0x6130 2 8 (-158017747898744) box12112_6_gram346 box12112_6_gram357
theorem box12112_6_gram345_checked : box12112_6_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram345_run box12112_6_gram345_left_eq box12112_6_gram345_right_eq box12112_6_gram346_checked box12112_6_gram357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
