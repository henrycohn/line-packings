module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_7_gram434_run : box12112_7_gram433_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram433_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram433_left

private def box12112_7_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram433_left 0 0 3 6 (60510983868484) false).map Grid.toRows)
private def box12112_7_gram434_left : Option (Grid 12) := box12112_7_gram434_leftRows.map Grid.ofRows
private theorem box12112_7_gram434_left_eq : splitChild? row12112Orientation.signs box12112_7_gram433_left 0 0 3 6 (60510983868484) false = box12112_7_gram434_left := by decide +kernel

private def box12112_7_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram433_left 0 0 3 6 (60510983868484) true).map Grid.toRows)
private def box12112_7_gram434_right : Option (Grid 12) := box12112_7_gram434_rightRows.map Grid.ofRows
private theorem box12112_7_gram434_right_eq : splitChild? row12112Orientation.signs box12112_7_gram433_left 0 0 3 6 (60510983868484) true = box12112_7_gram434_right := by decide +kernel

private def box12112_7_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram434_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_7_gram435_run0 : Option (Grid 12) := box12112_7_gram435_run0Rows.map Grid.ofRows
private theorem box12112_7_gram435_run0_eq : (box12112_7_gram434_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_7_gram435_run0 := by decide +kernel

private theorem box12112_7_gram435_run : box12112_7_gram434_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_7_gram435_run0 :=
  box12112_7_gram435_run0_eq

private def box12112_7_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram435_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram435_left : Option (Grid 12) := box12112_7_gram435_leftRows.map Grid.ofRows
private theorem box12112_7_gram435_left_eq : splitChild? row12112Orientation.signs box12112_7_gram435_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram435_left := by decide +kernel

private def box12112_7_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram435_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram435_right : Option (Grid 12) := box12112_7_gram435_rightRows.map Grid.ofRows
private theorem box12112_7_gram435_right_eq : splitChild? row12112Orientation.signs box12112_7_gram435_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram435_right := by decide +kernel

private theorem box12112_7_gram436_run : box12112_7_gram435_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram435_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram435_left

private def box12112_7_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram435_left 0 0 2 3 (50496767602751) false).map Grid.toRows)
private def box12112_7_gram436_left : Option (Grid 12) := box12112_7_gram436_leftRows.map Grid.ofRows
private theorem box12112_7_gram436_left_eq : splitChild? row12112Orientation.signs box12112_7_gram435_left 0 0 2 3 (50496767602751) false = box12112_7_gram436_left := by decide +kernel

private def box12112_7_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram435_left 0 0 2 3 (50496767602751) true).map Grid.toRows)
private def box12112_7_gram436_right : Option (Grid 12) := box12112_7_gram436_rightRows.map Grid.ofRows
private theorem box12112_7_gram436_right_eq : splitChild? row12112Orientation.signs box12112_7_gram435_left 0 0 2 3 (50496767602751) true = box12112_7_gram436_right := by decide +kernel

private def box12112_7_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram436_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532))).map Grid.toRows)
private def box12112_7_gram437_run0 : Option (Grid 12) := box12112_7_gram437_run0Rows.map Grid.ofRows
private theorem box12112_7_gram437_run0_eq : (box12112_7_gram436_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532)) = box12112_7_gram437_run0 := by decide +kernel

private theorem box12112_7_gram437_run : box12112_7_gram436_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532) = box12112_7_gram437_run0 :=
  box12112_7_gram437_run0_eq

def box12112_7_gram437 : Tree 12 := .close 6 0x63b776836382863286526532
private theorem box12112_7_gram437_checked : box12112_7_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram437_run (by decide +kernel)

private def box12112_7_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram436_right.bind (run row12112Orientation.signs 3 0x516261322130))).map Grid.toRows)
private def box12112_7_gram438_run0 : Option (Grid 12) := box12112_7_gram438_run0Rows.map Grid.ofRows
private theorem box12112_7_gram438_run0_eq : (box12112_7_gram436_right.bind (run row12112Orientation.signs 3 0x516261322130)) = box12112_7_gram438_run0 := by decide +kernel

private theorem box12112_7_gram438_run : box12112_7_gram436_right.bind (run row12112Orientation.signs 3 0x516261322130) = box12112_7_gram438_run0 :=
  box12112_7_gram438_run0_eq

private def box12112_7_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram438_run0 0 0 3 6 (36385210052191) false).map Grid.toRows)
private def box12112_7_gram438_left : Option (Grid 12) := box12112_7_gram438_leftRows.map Grid.ofRows
private theorem box12112_7_gram438_left_eq : splitChild? row12112Orientation.signs box12112_7_gram438_run0 0 0 3 6 (36385210052191) false = box12112_7_gram438_left := by decide +kernel

private def box12112_7_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram438_run0 0 0 3 6 (36385210052191) true).map Grid.toRows)
private def box12112_7_gram438_right : Option (Grid 12) := box12112_7_gram438_rightRows.map Grid.ofRows
private theorem box12112_7_gram438_right_eq : splitChild? row12112Orientation.signs box12112_7_gram438_run0 0 0 3 6 (36385210052191) true = box12112_7_gram438_right := by decide +kernel

private theorem box12112_7_gram439_run : box12112_7_gram438_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram438_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram438_left

private def box12112_7_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram438_left 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram439_left : Option (Grid 12) := box12112_7_gram439_leftRows.map Grid.ofRows
private theorem box12112_7_gram439_left_eq : splitChild? row12112Orientation.signs box12112_7_gram438_left 0 0 2 8 (-87828585099818) false = box12112_7_gram439_left := by decide +kernel

private def box12112_7_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram438_left 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram439_right : Option (Grid 12) := box12112_7_gram439_rightRows.map Grid.ofRows
private theorem box12112_7_gram439_right_eq : splitChild? row12112Orientation.signs box12112_7_gram438_left 0 0 2 8 (-87828585099818) true = box12112_7_gram439_right := by decide +kernel

private theorem box12112_7_gram440_run : box12112_7_gram439_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram439_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram439_left

private def box12112_7_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram439_left 0 0 2 3 (67061971354146) false).map Grid.toRows)
private def box12112_7_gram440_left : Option (Grid 12) := box12112_7_gram440_leftRows.map Grid.ofRows
private theorem box12112_7_gram440_left_eq : splitChild? row12112Orientation.signs box12112_7_gram439_left 0 0 2 3 (67061971354146) false = box12112_7_gram440_left := by decide +kernel

private def box12112_7_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram439_left 0 0 2 3 (67061971354146) true).map Grid.toRows)
private def box12112_7_gram440_right : Option (Grid 12) := box12112_7_gram440_rightRows.map Grid.ofRows
private theorem box12112_7_gram440_right_eq : splitChild? row12112Orientation.signs box12112_7_gram439_left 0 0 2 3 (67061971354146) true = box12112_7_gram440_right := by decide +kernel

private def box12112_7_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram440_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130))).map Grid.toRows)
private def box12112_7_gram441_run0 : Option (Grid 12) := box12112_7_gram441_run0Rows.map Grid.ofRows
private theorem box12112_7_gram441_run0_eq : (box12112_7_gram440_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130)) = box12112_7_gram441_run0 := by decide +kernel

private theorem box12112_7_gram441_run : box12112_7_gram440_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130) = box12112_7_gram441_run0 :=
  box12112_7_gram441_run0_eq

def box12112_7_gram441 : Tree 12 := .close 9 0x819484619182863286526532813261322130
private theorem box12112_7_gram441_checked : box12112_7_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram441_run (by decide +kernel)

private def box12112_7_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram440_right.bind (run row12112Orientation.signs 24 0x76b3b372b263b3728673b263b372763292717283b2637281a1949182813291639362b162815261325132927172302130))).map Grid.toRows)
private def box12112_7_gram442_run0 : Option (Grid 12) := box12112_7_gram442_run0Rows.map Grid.ofRows
private theorem box12112_7_gram442_run0_eq : (box12112_7_gram440_right.bind (run row12112Orientation.signs 24 0x76b3b372b263b3728673b263b372763292717283b2637281a1949182813291639362b162815261325132927172302130)) = box12112_7_gram442_run0 := by decide +kernel

private theorem box12112_7_gram442_run : box12112_7_gram440_right.bind (run row12112Orientation.signs 24 0x76b3b372b263b3728673b263b372763292717283b2637281a1949182813291639362b162815261325132927172302130) = box12112_7_gram442_run0 :=
  box12112_7_gram442_run0_eq

private def box12112_7_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram442_run0 0 0 3 6 (24322323144044) false).map Grid.toRows)
private def box12112_7_gram442_left : Option (Grid 12) := box12112_7_gram442_leftRows.map Grid.ofRows
private theorem box12112_7_gram442_left_eq : splitChild? row12112Orientation.signs box12112_7_gram442_run0 0 0 3 6 (24322323144044) false = box12112_7_gram442_left := by decide +kernel

private def box12112_7_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram442_run0 0 0 3 6 (24322323144044) true).map Grid.toRows)
private def box12112_7_gram442_right : Option (Grid 12) := box12112_7_gram442_rightRows.map Grid.ofRows
private theorem box12112_7_gram442_right_eq : splitChild? row12112Orientation.signs box12112_7_gram442_run0 0 0 3 6 (24322323144044) true = box12112_7_gram442_right := by decide +kernel

private def box12112_7_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram442_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372a1526532b13251329271a2b85386a8b576b3b873b863b563b2637263b372653276b3b2637263b372538676b3b26372636532b387538676b3b873b86386326532))).map Grid.toRows)
private def box12112_7_gram443_run0 : Option (Grid 12) := box12112_7_gram443_run0Rows.map Grid.ofRows
private theorem box12112_7_gram443_run0_eq : (box12112_7_gram442_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372a1526532b13251329271a2b85386a8b576b3b873b863b563b2637263b372653276b3b2637263b372538676b3b26372636532b387538676b3b873b86386326532)) = box12112_7_gram443_run0 := by decide +kernel

private def box12112_7_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram443_run0.bind (run row12112Orientation.signs 25 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372))).map Grid.toRows)
private def box12112_7_gram443_run32 : Option (Grid 12) := box12112_7_gram443_run32Rows.map Grid.ofRows
private theorem box12112_7_gram443_run32_eq : (box12112_7_gram443_run0.bind (run row12112Orientation.signs 25 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372)) = box12112_7_gram443_run32 := by decide +kernel

private theorem box12112_7_gram443_run : box12112_7_gram442_left.bind (run row12112Orientation.signs 57 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372a1526532b13251329271a2b85386a8b576b3b873b863b563b2637263b372653276b3b2637263b372538676b3b26372636532b387538676b3b873b86386326532) = box12112_7_gram443_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372a1526532b13251329271a2b85386a8b576b3b873b863b563b2637263b372653276b3b2637263b372538676b3b26372636532b387538676b3b873b86386326532 box12112_7_gram443_run0_eq (box12112_7_gram443_run32_eq)

def box12112_7_gram443 : Tree 12 := .close 57 0xb1a5a19491838152b13251bab1a5b563b263b3729362a1526532b13251baa2b85386a8b5b1a5b873b863b563b2637263b372a1526532b13251329271a2b85386a8b576b3b873b863b563b2637263b372653276b3b2637263b372538676b3b26372636532b387538676b3b873b86386326532
private theorem box12112_7_gram443_checked : box12112_7_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram442_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram443_run (by decide +kernel)

private def box12112_7_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram442_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b263b3728632a1948673b2637263916265326132))).map Grid.toRows)
private def box12112_7_gram444_run0 : Option (Grid 12) := box12112_7_gram444_run0Rows.map Grid.ofRows
private theorem box12112_7_gram444_run0_eq : (box12112_7_gram442_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b263b3728632a1948673b2637263916265326132)) = box12112_7_gram444_run0 := by decide +kernel

private theorem box12112_7_gram444_run : box12112_7_gram442_right.bind (run row12112Orientation.signs 29 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b263b3728632a1948673b2637263916265326132) = box12112_7_gram444_run0 :=
  box12112_7_gram444_run0_eq

def box12112_7_gram444 : Tree 12 := .close 29 0xb1a2a152a2b1a25151bab1a5b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b263b3728632a1948673b2637263916265326132
private theorem box12112_7_gram444_checked : box12112_7_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram444_run (by decide +kernel)

def box12112_7_gram442 : Tree 12 := .split 24 0x76b3b372b263b3728673b263b372763292717283b2637281a1949182813291639362b162815261325132927172302130 3 6 (24322323144044) box12112_7_gram443 box12112_7_gram444
private theorem box12112_7_gram442_checked : box12112_7_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram440_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram442_run box12112_7_gram442_left_eq box12112_7_gram442_right_eq box12112_7_gram443_checked box12112_7_gram444_checked

def box12112_7_gram440 : Tree 12 := .split 0 0x0 2 3 (67061971354146) box12112_7_gram441 box12112_7_gram442
private theorem box12112_7_gram440_checked : box12112_7_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram439_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram440_run box12112_7_gram440_left_eq box12112_7_gram440_right_eq box12112_7_gram441_checked box12112_7_gram442_checked

private def box12112_7_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram439_right.bind (run row12112Orientation.signs 10 0x8194918284619286863261838163618286528132))).map Grid.toRows)
private def box12112_7_gram445_run0 : Option (Grid 12) := box12112_7_gram445_run0Rows.map Grid.ofRows
private theorem box12112_7_gram445_run0_eq : (box12112_7_gram439_right.bind (run row12112Orientation.signs 10 0x8194918284619286863261838163618286528132)) = box12112_7_gram445_run0 := by decide +kernel

private theorem box12112_7_gram445_run : box12112_7_gram439_right.bind (run row12112Orientation.signs 10 0x8194918284619286863261838163618286528132) = box12112_7_gram445_run0 :=
  box12112_7_gram445_run0_eq

def box12112_7_gram445 : Tree 12 := .close 10 0x8194918284619286863261838163618286528132
private theorem box12112_7_gram445_checked : box12112_7_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram445_run (by decide +kernel)

def box12112_7_gram439 : Tree 12 := .split 0 0x0 2 8 (-87828585099818) box12112_7_gram440 box12112_7_gram445
private theorem box12112_7_gram439_checked : box12112_7_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram439_run box12112_7_gram439_left_eq box12112_7_gram439_right_eq box12112_7_gram440_checked box12112_7_gram445_checked

private def box12112_7_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram438_right.bind (run row12112Orientation.signs 2 0x72636532))).map Grid.toRows)
private def box12112_7_gram446_run0 : Option (Grid 12) := box12112_7_gram446_run0Rows.map Grid.ofRows
private theorem box12112_7_gram446_run0_eq : (box12112_7_gram438_right.bind (run row12112Orientation.signs 2 0x72636532)) = box12112_7_gram446_run0 := by decide +kernel

private theorem box12112_7_gram446_run : box12112_7_gram438_right.bind (run row12112Orientation.signs 2 0x72636532) = box12112_7_gram446_run0 :=
  box12112_7_gram446_run0_eq

private def box12112_7_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram446_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram446_left : Option (Grid 12) := box12112_7_gram446_leftRows.map Grid.ofRows
private theorem box12112_7_gram446_left_eq : splitChild? row12112Orientation.signs box12112_7_gram446_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram446_left := by decide +kernel

private def box12112_7_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram446_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram446_right : Option (Grid 12) := box12112_7_gram446_rightRows.map Grid.ofRows
private theorem box12112_7_gram446_right_eq : splitChild? row12112Orientation.signs box12112_7_gram446_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram446_right := by decide +kernel

private theorem box12112_7_gram447_run : box12112_7_gram446_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram446_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram446_left

private def box12112_7_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram446_left 0 0 2 3 (67061971354146) false).map Grid.toRows)
private def box12112_7_gram447_left : Option (Grid 12) := box12112_7_gram447_leftRows.map Grid.ofRows
private theorem box12112_7_gram447_left_eq : splitChild? row12112Orientation.signs box12112_7_gram446_left 0 0 2 3 (67061971354146) false = box12112_7_gram447_left := by decide +kernel

private def box12112_7_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram446_left 0 0 2 3 (67061971354146) true).map Grid.toRows)
private def box12112_7_gram447_right : Option (Grid 12) := box12112_7_gram447_rightRows.map Grid.ofRows
private theorem box12112_7_gram447_right_eq : splitChild? row12112Orientation.signs box12112_7_gram446_left 0 0 2 3 (67061971354146) true = box12112_7_gram447_right := by decide +kernel

private def box12112_7_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram447_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621816363829182618286526532813261322130))).map Grid.toRows)
private def box12112_7_gram448_run0 : Option (Grid 12) := box12112_7_gram448_run0Rows.map Grid.ofRows
private theorem box12112_7_gram448_run0_eq : (box12112_7_gram447_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621816363829182618286526532813261322130)) = box12112_7_gram448_run0 := by decide +kernel

private theorem box12112_7_gram448_run : box12112_7_gram447_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621816363829182618286526532813261322130) = box12112_7_gram448_run0 :=
  box12112_7_gram448_run0_eq

def box12112_7_gram448 : Tree 12 := .close 16 0x6194918464838632438184618621816363829182618286526532813261322130
private theorem box12112_7_gram448_checked : box12112_7_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram448_run (by decide +kernel)

private def box12112_7_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram447_right.bind (run row12112Orientation.signs 32 0x32b6b386b873b273b372b321b1a5b563b263b372b1726532713253867283b263b372863272818621a194518291628652813292717283b26391639362b16281526132513292712130))).map Grid.toRows)
private def box12112_7_gram449_run0 : Option (Grid 12) := box12112_7_gram449_run0Rows.map Grid.ofRows
private theorem box12112_7_gram449_run0_eq : (box12112_7_gram447_right.bind (run row12112Orientation.signs 32 0x32b6b386b873b273b372b321b1a5b563b263b372b1726532713253867283b263b372863272818621a194518291628652813292717283b26391639362b16281526132513292712130)) = box12112_7_gram449_run0 := by decide +kernel

private def box12112_7_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram449_run0.bind (run row12112Orientation.signs 4 0x32b6b386b873b273))).map Grid.toRows)
private def box12112_7_gram449_run32 : Option (Grid 12) := box12112_7_gram449_run32Rows.map Grid.ofRows
private theorem box12112_7_gram449_run32_eq : (box12112_7_gram449_run0.bind (run row12112Orientation.signs 4 0x32b6b386b873b273)) = box12112_7_gram449_run32 := by decide +kernel

private theorem box12112_7_gram449_run : box12112_7_gram447_right.bind (run row12112Orientation.signs 36 0x32b6b386b873b273b372b321b1a5b563b263b372b1726532713253867283b263b372863272818621a194518291628652813292717283b26391639362b16281526132513292712130) = box12112_7_gram449_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x32b6b386b873b273b372b321b1a5b563b263b372b1726532713253867283b263b372863272818621a194518291628652813292717283b26391639362b16281526132513292712130 box12112_7_gram449_run0_eq (box12112_7_gram449_run32_eq)

def box12112_7_gram449 : Tree 12 := .close 36 0x32b6b386b873b273b372b321b1a5b563b263b372b1726532713253867283b263b372863272818621a194518291628652813292717283b26391639362b16281526132513292712130
private theorem box12112_7_gram449_checked : box12112_7_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram449_run (by decide +kernel)

def box12112_7_gram447 : Tree 12 := .split 0 0x0 2 3 (67061971354146) box12112_7_gram448 box12112_7_gram449
private theorem box12112_7_gram447_checked : box12112_7_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram447_run box12112_7_gram447_left_eq box12112_7_gram447_right_eq box12112_7_gram448_checked box12112_7_gram449_checked

private def box12112_7_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram446_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_7_gram450_run0 : Option (Grid 12) := box12112_7_gram450_run0Rows.map Grid.ofRows
private theorem box12112_7_gram450_run0_eq : (box12112_7_gram446_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_7_gram450_run0 := by decide +kernel

private theorem box12112_7_gram450_run : box12112_7_gram446_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_7_gram450_run0 :=
  box12112_7_gram450_run0_eq

def box12112_7_gram450 : Tree 12 := .close 2 0x86528632
private theorem box12112_7_gram450_checked : box12112_7_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram446_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram450_run (by decide +kernel)

def box12112_7_gram446 : Tree 12 := .split 2 0x72636532 2 8 (-87828585099818) box12112_7_gram447 box12112_7_gram450
private theorem box12112_7_gram446_checked : box12112_7_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram446_run box12112_7_gram446_left_eq box12112_7_gram446_right_eq box12112_7_gram447_checked box12112_7_gram450_checked

def box12112_7_gram438 : Tree 12 := .split 3 0x516261322130 3 6 (36385210052191) box12112_7_gram439 box12112_7_gram446
private theorem box12112_7_gram438_checked : box12112_7_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram438_run box12112_7_gram438_left_eq box12112_7_gram438_right_eq box12112_7_gram439_checked box12112_7_gram446_checked

def box12112_7_gram436 : Tree 12 := .split 0 0x0 2 3 (50496767602751) box12112_7_gram437 box12112_7_gram438
private theorem box12112_7_gram436_checked : box12112_7_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram436_run box12112_7_gram436_left_eq box12112_7_gram436_right_eq box12112_7_gram437_checked box12112_7_gram438_checked

private def box12112_7_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram435_right.bind (run row12112Orientation.signs 2 0x83628652))).map Grid.toRows)
private def box12112_7_gram451_run0 : Option (Grid 12) := box12112_7_gram451_run0Rows.map Grid.ofRows
private theorem box12112_7_gram451_run0_eq : (box12112_7_gram435_right.bind (run row12112Orientation.signs 2 0x83628652)) = box12112_7_gram451_run0 := by decide +kernel

private theorem box12112_7_gram451_run : box12112_7_gram435_right.bind (run row12112Orientation.signs 2 0x83628652) = box12112_7_gram451_run0 :=
  box12112_7_gram451_run0_eq

def box12112_7_gram451 : Tree 12 := .close 2 0x83628652
private theorem box12112_7_gram451_checked : box12112_7_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram451_run (by decide +kernel)

def box12112_7_gram435 : Tree 12 := .split 3 0x613065326032 2 8 (-64341176766532) box12112_7_gram436 box12112_7_gram451
private theorem box12112_7_gram435_checked : box12112_7_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram435_run box12112_7_gram435_left_eq box12112_7_gram435_right_eq box12112_7_gram436_checked box12112_7_gram451_checked

private def box12112_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram434_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_7_gram452_run0 : Option (Grid 12) := box12112_7_gram452_run0Rows.map Grid.ofRows
private theorem box12112_7_gram452_run0_eq : (box12112_7_gram434_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_7_gram452_run0 := by decide +kernel

private theorem box12112_7_gram452_run : box12112_7_gram434_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_7_gram452_run0 :=
  box12112_7_gram452_run0_eq

private def box12112_7_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram452_run0 0 0 2 8 (-64341176766532) false).map Grid.toRows)
private def box12112_7_gram452_left : Option (Grid 12) := box12112_7_gram452_leftRows.map Grid.ofRows
private theorem box12112_7_gram452_left_eq : splitChild? row12112Orientation.signs box12112_7_gram452_run0 0 0 2 8 (-64341176766532) false = box12112_7_gram452_left := by decide +kernel

private def box12112_7_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram452_run0 0 0 2 8 (-64341176766532) true).map Grid.toRows)
private def box12112_7_gram452_right : Option (Grid 12) := box12112_7_gram452_rightRows.map Grid.ofRows
private theorem box12112_7_gram452_right_eq : splitChild? row12112Orientation.signs box12112_7_gram452_run0 0 0 2 8 (-64341176766532) true = box12112_7_gram452_right := by decide +kernel

private def box12112_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram452_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_7_gram453_run0 : Option (Grid 12) := box12112_7_gram453_run0Rows.map Grid.ofRows
private theorem box12112_7_gram453_run0_eq : (box12112_7_gram452_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_7_gram453_run0 := by decide +kernel

private theorem box12112_7_gram453_run : box12112_7_gram452_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_7_gram453_run0 :=
  box12112_7_gram453_run0_eq

private def box12112_7_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram453_run0 0 0 2 3 (50496767602751) false).map Grid.toRows)
private def box12112_7_gram453_left : Option (Grid 12) := box12112_7_gram453_leftRows.map Grid.ofRows
private theorem box12112_7_gram453_left_eq : splitChild? row12112Orientation.signs box12112_7_gram453_run0 0 0 2 3 (50496767602751) false = box12112_7_gram453_left := by decide +kernel

private def box12112_7_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram453_run0 0 0 2 3 (50496767602751) true).map Grid.toRows)
private def box12112_7_gram453_right : Option (Grid 12) := box12112_7_gram453_rightRows.map Grid.ofRows
private theorem box12112_7_gram453_right_eq : splitChild? row12112Orientation.signs box12112_7_gram453_run0 0 0 2 3 (50496767602751) true = box12112_7_gram453_right := by decide +kernel

private def box12112_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram453_left.bind (run row12112Orientation.signs 9 0x863232808620826580628652863265326032))).map Grid.toRows)
private def box12112_7_gram454_run0 : Option (Grid 12) := box12112_7_gram454_run0Rows.map Grid.ofRows
private theorem box12112_7_gram454_run0_eq : (box12112_7_gram453_left.bind (run row12112Orientation.signs 9 0x863232808620826580628652863265326032)) = box12112_7_gram454_run0 := by decide +kernel

private theorem box12112_7_gram454_run : box12112_7_gram453_left.bind (run row12112Orientation.signs 9 0x863232808620826580628652863265326032) = box12112_7_gram454_run0 :=
  box12112_7_gram454_run0_eq

def box12112_7_gram454 : Tree 12 := .close 9 0x863232808620826580628652863265326032
private theorem box12112_7_gram454_checked : box12112_7_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram453_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram454_run (by decide +kernel)

private def box12112_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram453_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_7_gram455_run0 : Option (Grid 12) := box12112_7_gram455_run0Rows.map Grid.ofRows
private theorem box12112_7_gram455_run0_eq : (box12112_7_gram453_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_7_gram455_run0 := by decide +kernel

private theorem box12112_7_gram455_run : box12112_7_gram453_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_7_gram455_run0 :=
  box12112_7_gram455_run0_eq

private def box12112_7_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram455_run0 0 0 3 6 (84636757684777) false).map Grid.toRows)
private def box12112_7_gram455_left : Option (Grid 12) := box12112_7_gram455_leftRows.map Grid.ofRows
private theorem box12112_7_gram455_left_eq : splitChild? row12112Orientation.signs box12112_7_gram455_run0 0 0 3 6 (84636757684777) false = box12112_7_gram455_left := by decide +kernel

private def box12112_7_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram455_run0 0 0 3 6 (84636757684777) true).map Grid.toRows)
private def box12112_7_gram455_right : Option (Grid 12) := box12112_7_gram455_rightRows.map Grid.ofRows
private theorem box12112_7_gram455_right_eq : splitChild? row12112Orientation.signs box12112_7_gram455_run0 0 0 3 6 (84636757684777) true = box12112_7_gram455_right := by decide +kernel

private def box12112_7_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram455_left.bind (run row12112Orientation.signs 4 0x7563726376838652))).map Grid.toRows)
private def box12112_7_gram456_run0 : Option (Grid 12) := box12112_7_gram456_run0Rows.map Grid.ofRows
private theorem box12112_7_gram456_run0_eq : (box12112_7_gram455_left.bind (run row12112Orientation.signs 4 0x7563726376838652)) = box12112_7_gram456_run0 := by decide +kernel

private theorem box12112_7_gram456_run : box12112_7_gram455_left.bind (run row12112Orientation.signs 4 0x7563726376838652) = box12112_7_gram456_run0 :=
  box12112_7_gram456_run0_eq

private def box12112_7_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram456_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram456_left : Option (Grid 12) := box12112_7_gram456_leftRows.map Grid.ofRows
private theorem box12112_7_gram456_left_eq : splitChild? row12112Orientation.signs box12112_7_gram456_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram456_left := by decide +kernel

private def box12112_7_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram456_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram456_right : Option (Grid 12) := box12112_7_gram456_rightRows.map Grid.ofRows
private theorem box12112_7_gram456_right_eq : splitChild? row12112Orientation.signs box12112_7_gram456_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram456_right := by decide +kernel

private def box12112_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram456_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_7_gram457_run0 : Option (Grid 12) := box12112_7_gram457_run0Rows.map Grid.ofRows
private theorem box12112_7_gram457_run0_eq : (box12112_7_gram456_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_7_gram457_run0 := by decide +kernel

private theorem box12112_7_gram457_run : box12112_7_gram456_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_7_gram457_run0 :=
  box12112_7_gram457_run0_eq

private def box12112_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram457_run0 0 0 2 3 (67061971354146) false).map Grid.toRows)
private def box12112_7_gram457_left : Option (Grid 12) := box12112_7_gram457_leftRows.map Grid.ofRows
private theorem box12112_7_gram457_left_eq : splitChild? row12112Orientation.signs box12112_7_gram457_run0 0 0 2 3 (67061971354146) false = box12112_7_gram457_left := by decide +kernel

private def box12112_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram457_run0 0 0 2 3 (67061971354146) true).map Grid.toRows)
private def box12112_7_gram457_right : Option (Grid 12) := box12112_7_gram457_rightRows.map Grid.ofRows
private theorem box12112_7_gram457_right_eq : splitChild? row12112Orientation.signs box12112_7_gram457_run0 0 0 2 3 (67061971354146) true = box12112_7_gram457_right := by decide +kernel

private def box12112_7_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram457_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_7_gram458_run0 : Option (Grid 12) := box12112_7_gram458_run0Rows.map Grid.ofRows
private theorem box12112_7_gram458_run0_eq : (box12112_7_gram457_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_7_gram458_run0 := by decide +kernel

private theorem box12112_7_gram458_run : box12112_7_gram457_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_7_gram458_run0 :=
  box12112_7_gram458_run0_eq

def box12112_7_gram458 : Tree 12 := .close 3 0x865286326532
private theorem box12112_7_gram458_checked : box12112_7_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram457_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram458_run (by decide +kernel)

private def box12112_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram457_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b160a1947283b2637263b06391626132603292712130))).map Grid.toRows)
private def box12112_7_gram459_run0 : Option (Grid 12) := box12112_7_gram459_run0Rows.map Grid.ofRows
private theorem box12112_7_gram459_run0_eq : (box12112_7_gram457_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b160a1947283b2637263b06391626132603292712130)) = box12112_7_gram459_run0 := by decide +kernel

private theorem box12112_7_gram459_run : box12112_7_gram457_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372653271325132b160a1947283b2637263b06391626132603292712130) = box12112_7_gram459_run0 :=
  box12112_7_gram459_run0_eq

def box12112_7_gram459 : Tree 12 := .close 19 0x21b7b1a5b563b263b372653271325132b160a1947283b2637263b06391626132603292712130
private theorem box12112_7_gram459_checked : box12112_7_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram459_run (by decide +kernel)

def box12112_7_gram457 : Tree 12 := .split 1 0x7285 2 3 (67061971354146) box12112_7_gram458 box12112_7_gram459
private theorem box12112_7_gram457_checked : box12112_7_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram457_run box12112_7_gram457_left_eq box12112_7_gram457_right_eq box12112_7_gram458_checked box12112_7_gram459_checked

private def box12112_7_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram456_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_7_gram460_run0 : Option (Grid 12) := box12112_7_gram460_run0Rows.map Grid.ofRows
private theorem box12112_7_gram460_run0_eq : (box12112_7_gram456_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_7_gram460_run0 := by decide +kernel

private theorem box12112_7_gram460_run : box12112_7_gram456_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_7_gram460_run0 :=
  box12112_7_gram460_run0_eq

def box12112_7_gram460 : Tree 12 := .close 2 0x86328620
private theorem box12112_7_gram460_checked : box12112_7_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram456_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram460_run (by decide +kernel)

def box12112_7_gram456 : Tree 12 := .split 4 0x7563726376838652 2 8 (-87828585099818) box12112_7_gram457 box12112_7_gram460
private theorem box12112_7_gram456_checked : box12112_7_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram456_run box12112_7_gram456_left_eq box12112_7_gram456_right_eq box12112_7_gram457_checked box12112_7_gram460_checked

private def box12112_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram455_right.bind (run row12112Orientation.signs 8 0x72857563b26372637683865265326032))).map Grid.toRows)
private def box12112_7_gram461_run0 : Option (Grid 12) := box12112_7_gram461_run0Rows.map Grid.ofRows
private theorem box12112_7_gram461_run0_eq : (box12112_7_gram455_right.bind (run row12112Orientation.signs 8 0x72857563b26372637683865265326032)) = box12112_7_gram461_run0 := by decide +kernel

private theorem box12112_7_gram461_run : box12112_7_gram455_right.bind (run row12112Orientation.signs 8 0x72857563b26372637683865265326032) = box12112_7_gram461_run0 :=
  box12112_7_gram461_run0_eq

private def box12112_7_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram461_run0 0 0 2 8 (-87828585099818) false).map Grid.toRows)
private def box12112_7_gram461_left : Option (Grid 12) := box12112_7_gram461_leftRows.map Grid.ofRows
private theorem box12112_7_gram461_left_eq : splitChild? row12112Orientation.signs box12112_7_gram461_run0 0 0 2 8 (-87828585099818) false = box12112_7_gram461_left := by decide +kernel

private def box12112_7_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram461_run0 0 0 2 8 (-87828585099818) true).map Grid.toRows)
private def box12112_7_gram461_right : Option (Grid 12) := box12112_7_gram461_rightRows.map Grid.ofRows
private theorem box12112_7_gram461_right_eq : splitChild? row12112Orientation.signs box12112_7_gram461_run0 0 0 2 8 (-87828585099818) true = box12112_7_gram461_right := by decide +kernel

private def box12112_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram461_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b372b3627285b263b372))).map Grid.toRows)
private def box12112_7_gram462_run0 : Option (Grid 12) := box12112_7_gram462_run0Rows.map Grid.ofRows
private theorem box12112_7_gram462_run0_eq : (box12112_7_gram461_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b372b3627285b263b372)) = box12112_7_gram462_run0 := by decide +kernel

private theorem box12112_7_gram462_run : box12112_7_gram461_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b372b3627285b263b372) = box12112_7_gram462_run0 :=
  box12112_7_gram462_run0_eq

def box12112_7_gram462 : Tree 12 := .close 11 0x32b6b273b372b3627283b263b372b3627285b263b372
private theorem box12112_7_gram462_checked : box12112_7_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram462_run (by decide +kernel)

private def box12112_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram461_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_7_gram463_run0 : Option (Grid 12) := box12112_7_gram463_run0Rows.map Grid.ofRows
private theorem box12112_7_gram463_run0_eq : (box12112_7_gram461_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_7_gram463_run0 := by decide +kernel

private theorem box12112_7_gram463_run : box12112_7_gram461_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_7_gram463_run0 :=
  box12112_7_gram463_run0_eq

def box12112_7_gram463 : Tree 12 := .close 2 0x86328620
private theorem box12112_7_gram463_checked : box12112_7_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram463_run (by decide +kernel)

def box12112_7_gram461 : Tree 12 := .split 8 0x72857563b26372637683865265326032 2 8 (-87828585099818) box12112_7_gram462 box12112_7_gram463
private theorem box12112_7_gram461_checked : box12112_7_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram461_run box12112_7_gram461_left_eq box12112_7_gram461_right_eq box12112_7_gram462_checked box12112_7_gram463_checked

def box12112_7_gram455 : Tree 12 := .split 5 0x51626532613260322130 3 6 (84636757684777) box12112_7_gram456 box12112_7_gram461
private theorem box12112_7_gram455_checked : box12112_7_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram453_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram455_run box12112_7_gram455_left_eq box12112_7_gram455_right_eq box12112_7_gram456_checked box12112_7_gram461_checked

def box12112_7_gram453 : Tree 12 := .split 1 0x6582 2 3 (50496767602751) box12112_7_gram454 box12112_7_gram455
private theorem box12112_7_gram453_checked : box12112_7_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram452_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram453_run box12112_7_gram453_left_eq box12112_7_gram453_right_eq box12112_7_gram454_checked box12112_7_gram455_checked

private def box12112_7_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram452_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_7_gram464_run0 : Option (Grid 12) := box12112_7_gram464_run0Rows.map Grid.ofRows
private theorem box12112_7_gram464_run0_eq : (box12112_7_gram452_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_7_gram464_run0 := by decide +kernel

private theorem box12112_7_gram464_run : box12112_7_gram452_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_7_gram464_run0 :=
  box12112_7_gram464_run0_eq

private def box12112_7_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram464_run0 0 0 2 3 (50496767602751) false).map Grid.toRows)
private def box12112_7_gram464_left : Option (Grid 12) := box12112_7_gram464_leftRows.map Grid.ofRows
private theorem box12112_7_gram464_left_eq : splitChild? row12112Orientation.signs box12112_7_gram464_run0 0 0 2 3 (50496767602751) false = box12112_7_gram464_left := by decide +kernel

private def box12112_7_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram464_run0 0 0 2 3 (50496767602751) true).map Grid.toRows)
private def box12112_7_gram464_right : Option (Grid 12) := box12112_7_gram464_rightRows.map Grid.ofRows
private theorem box12112_7_gram464_right_eq : splitChild? row12112Orientation.signs box12112_7_gram464_run0 0 0 2 3 (50496767602751) true = box12112_7_gram464_right := by decide +kernel

private def box12112_7_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram464_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_7_gram465_run0 : Option (Grid 12) := box12112_7_gram465_run0Rows.map Grid.ofRows
private theorem box12112_7_gram465_run0_eq : (box12112_7_gram464_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_7_gram465_run0 := by decide +kernel

private theorem box12112_7_gram465_run : box12112_7_gram464_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_7_gram465_run0 :=
  box12112_7_gram465_run0_eq

def box12112_7_gram465 : Tree 12 := .close 2 0x63526532
private theorem box12112_7_gram465_checked : box12112_7_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram464_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram465_run (by decide +kernel)

private def box12112_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram464_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_7_gram466_run0 : Option (Grid 12) := box12112_7_gram466_run0Rows.map Grid.ofRows
private theorem box12112_7_gram466_run0_eq : (box12112_7_gram464_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_7_gram466_run0 := by decide +kernel

private theorem box12112_7_gram466_run : box12112_7_gram464_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_7_gram466_run0 :=
  box12112_7_gram466_run0_eq

def box12112_7_gram466 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_7_gram466_checked : box12112_7_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram466_run (by decide +kernel)

def box12112_7_gram464 : Tree 12 := .split 1 0x6582 2 3 (50496767602751) box12112_7_gram465 box12112_7_gram466
private theorem box12112_7_gram464_checked : box12112_7_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram452_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram464_run box12112_7_gram464_left_eq box12112_7_gram464_right_eq box12112_7_gram465_checked box12112_7_gram466_checked

def box12112_7_gram452 : Tree 12 := .split 2 0x61308673 2 8 (-64341176766532) box12112_7_gram453 box12112_7_gram464
private theorem box12112_7_gram452_checked : box12112_7_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram452_run box12112_7_gram452_left_eq box12112_7_gram452_right_eq box12112_7_gram453_checked box12112_7_gram464_checked

def box12112_7_gram434 : Tree 12 := .split 0 0x0 3 6 (60510983868484) box12112_7_gram435 box12112_7_gram452
theorem box12112_7_gram434_checked : box12112_7_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram434_run box12112_7_gram434_left_eq box12112_7_gram434_right_eq box12112_7_gram435_checked box12112_7_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
