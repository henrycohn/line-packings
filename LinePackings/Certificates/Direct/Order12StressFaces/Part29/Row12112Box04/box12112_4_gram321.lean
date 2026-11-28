module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_4_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram269_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_4_gram321_run0 : Option (Grid 12) := box12112_4_gram321_run0Rows.map Grid.ofRows
private theorem box12112_4_gram321_run0_eq : (box12112_4_gram269_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_4_gram321_run0 := by decide +kernel

private theorem box12112_4_gram321_run : box12112_4_gram269_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_4_gram321_run0 :=
  box12112_4_gram321_run0_eq

private def box12112_4_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram321_run0 0 0 2 8 (-157471987160356) false).map Grid.toRows)
private def box12112_4_gram321_left : Option (Grid 12) := box12112_4_gram321_leftRows.map Grid.ofRows
private theorem box12112_4_gram321_left_eq : splitChild? row12112Orientation.signs box12112_4_gram321_run0 0 0 2 8 (-157471987160356) false = box12112_4_gram321_left := by decide +kernel

private def box12112_4_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram321_run0 0 0 2 8 (-157471987160356) true).map Grid.toRows)
private def box12112_4_gram321_right : Option (Grid 12) := box12112_4_gram321_rightRows.map Grid.ofRows
private theorem box12112_4_gram321_right_eq : splitChild? row12112Orientation.signs box12112_4_gram321_run0 0 0 2 8 (-157471987160356) true = box12112_4_gram321_right := by decide +kernel

private def box12112_4_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram321_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_4_gram322_run0 : Option (Grid 12) := box12112_4_gram322_run0Rows.map Grid.ofRows
private theorem box12112_4_gram322_run0_eq : (box12112_4_gram321_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_4_gram322_run0 := by decide +kernel

private theorem box12112_4_gram322_run : box12112_4_gram321_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_4_gram322_run0 :=
  box12112_4_gram322_run0_eq

private def box12112_4_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram322_run0 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram322_left : Option (Grid 12) := box12112_4_gram322_leftRows.map Grid.ofRows
private theorem box12112_4_gram322_left_eq : splitChild? row12112Orientation.signs box12112_4_gram322_run0 0 0 2 3 (46583895623567) false = box12112_4_gram322_left := by decide +kernel

private def box12112_4_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram322_run0 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram322_right : Option (Grid 12) := box12112_4_gram322_rightRows.map Grid.ofRows
private theorem box12112_4_gram322_right_eq : splitChild? row12112Orientation.signs box12112_4_gram322_run0 0 0 2 3 (46583895623567) true = box12112_4_gram322_right := by decide +kernel

private def box12112_4_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram322_left.bind (run row12112Orientation.signs 7 0xb173b387b873b362b26372832130))).map Grid.toRows)
private def box12112_4_gram323_run0 : Option (Grid 12) := box12112_4_gram323_run0Rows.map Grid.ofRows
private theorem box12112_4_gram323_run0_eq : (box12112_4_gram322_left.bind (run row12112Orientation.signs 7 0xb173b387b873b362b26372832130)) = box12112_4_gram323_run0 := by decide +kernel

private theorem box12112_4_gram323_run : box12112_4_gram322_left.bind (run row12112Orientation.signs 7 0xb173b387b873b362b26372832130) = box12112_4_gram323_run0 :=
  box12112_4_gram323_run0_eq

private def box12112_4_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram323_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram323_left : Option (Grid 12) := box12112_4_gram323_leftRows.map Grid.ofRows
private theorem box12112_4_gram323_left_eq : splitChild? row12112Orientation.signs box12112_4_gram323_run0 0 0 3 6 (83676461988377) false = box12112_4_gram323_left := by decide +kernel

private def box12112_4_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram323_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram323_right : Option (Grid 12) := box12112_4_gram323_rightRows.map Grid.ofRows
private theorem box12112_4_gram323_right_eq : splitChild? row12112Orientation.signs box12112_4_gram323_run0 0 0 3 6 (83676461988377) true = box12112_4_gram323_right := by decide +kernel

private def box12112_4_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram323_left.bind (run row12112Orientation.signs 6 0x7563b3877683b87365326132))).map Grid.toRows)
private def box12112_4_gram324_run0 : Option (Grid 12) := box12112_4_gram324_run0Rows.map Grid.ofRows
private theorem box12112_4_gram324_run0_eq : (box12112_4_gram323_left.bind (run row12112Orientation.signs 6 0x7563b3877683b87365326132)) = box12112_4_gram324_run0 := by decide +kernel

private theorem box12112_4_gram324_run : box12112_4_gram323_left.bind (run row12112Orientation.signs 6 0x7563b3877683b87365326132) = box12112_4_gram324_run0 :=
  box12112_4_gram324_run0_eq

private def box12112_4_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram324_run0 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram324_left : Option (Grid 12) := box12112_4_gram324_leftRows.map Grid.ofRows
private theorem box12112_4_gram324_left_eq : splitChild? row12112Orientation.signs box12112_4_gram324_run0 0 0 2 8 (-181091730033101) false = box12112_4_gram324_left := by decide +kernel

private def box12112_4_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram324_run0 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram324_right : Option (Grid 12) := box12112_4_gram324_rightRows.map Grid.ofRows
private theorem box12112_4_gram324_right_eq : splitChild? row12112Orientation.signs box12112_4_gram324_run0 0 0 2 8 (-181091730033101) true = box12112_4_gram324_right := by decide +kernel

private def box12112_4_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram324_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram325_run0 : Option (Grid 12) := box12112_4_gram325_run0Rows.map Grid.ofRows
private theorem box12112_4_gram325_run0_eq : (box12112_4_gram324_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram325_run0 := by decide +kernel

private theorem box12112_4_gram325_run : box12112_4_gram324_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram325_run0 :=
  box12112_4_gram325_run0_eq

def box12112_4_gram325 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram325_checked : box12112_4_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram325_run (by decide +kernel)

private def box12112_4_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram324_right.bind (run row12112Orientation.signs 32 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b132728576b3b5637563b263b372728576b3b263b372b36275b87285b873b5637563b26376b2b372b36272857563b26376b2b372b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_4_gram326_run0 : Option (Grid 12) := box12112_4_gram326_run0Rows.map Grid.ofRows
private theorem box12112_4_gram326_run0_eq : (box12112_4_gram324_right.bind (run row12112Orientation.signs 32 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b132728576b3b5637563b263b372728576b3b263b372b36275b87285b873b5637563b26376b2b372b36272857563b26376b2b372b263b372b362b263b372b3627285b263)) = box12112_4_gram326_run0 := by decide +kernel

private def box12112_4_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram326_run0.bind (run row12112Orientation.signs 32 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b1327285))).map Grid.toRows)
private def box12112_4_gram326_run32 : Option (Grid 12) := box12112_4_gram326_run32Rows.map Grid.ofRows
private theorem box12112_4_gram326_run32_eq : (box12112_4_gram326_run0.bind (run row12112Orientation.signs 32 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b1327285)) = box12112_4_gram326_run32 := by decide +kernel

private def box12112_4_gram326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram326_run32.bind (run row12112Orientation.signs 8 0xa2b8728572b3b8737563b26376b2b372))).map Grid.toRows)
private def box12112_4_gram326_run64 : Option (Grid 12) := box12112_4_gram326_run64Rows.map Grid.ofRows
private theorem box12112_4_gram326_run64_eq : (box12112_4_gram326_run32.bind (run row12112Orientation.signs 8 0xa2b8728572b3b8737563b26376b2b372)) = box12112_4_gram326_run64 := by decide +kernel

private theorem box12112_4_gram326_run : box12112_4_gram324_right.bind (run row12112Orientation.signs 72 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b132728576b3b5637563b263b372728576b3b263b372b36275b87285b873b5637563b26376b2b372b36272857563b26376b2b372b263b372b362b263b372b3627285b263) = box12112_4_gram326_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b132728576b3b5637563b263b372728576b3b263b372b36275b87285b873b5637563b26376b2b372b36272857563b26376b2b372b263b372b362b263b372b3627285b263 box12112_4_gram326_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b1327285 box12112_4_gram326_run32_eq (box12112_4_gram326_run64_eq))

private def box12112_4_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram326_run64 0 0 2 3 (31168712773726) false).map Grid.toRows)
private def box12112_4_gram326_left : Option (Grid 12) := box12112_4_gram326_leftRows.map Grid.ofRows
private theorem box12112_4_gram326_left_eq : splitChild? row12112Orientation.signs box12112_4_gram326_run64 0 0 2 3 (31168712773726) false = box12112_4_gram326_left := by decide +kernel

private def box12112_4_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram326_run64 0 0 2 3 (31168712773726) true).map Grid.toRows)
private def box12112_4_gram326_right : Option (Grid 12) := box12112_4_gram326_rightRows.map Grid.ofRows
private theorem box12112_4_gram326_right_eq : splitChild? row12112Orientation.signs box12112_4_gram326_run64 0 0 2 3 (31168712773726) true = box12112_4_gram326_right := by decide +kernel

private def box12112_4_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram326_left.bind (run row12112Orientation.signs 19 0x51baa1b85187a8b575b381b3b583b183b873b563b372b362a15281526532b132713251322130))).map Grid.toRows)
private def box12112_4_gram327_run0 : Option (Grid 12) := box12112_4_gram327_run0Rows.map Grid.ofRows
private theorem box12112_4_gram327_run0_eq : (box12112_4_gram326_left.bind (run row12112Orientation.signs 19 0x51baa1b85187a8b575b381b3b583b183b873b563b372b362a15281526532b132713251322130)) = box12112_4_gram327_run0 := by decide +kernel

private theorem box12112_4_gram327_run : box12112_4_gram326_left.bind (run row12112Orientation.signs 19 0x51baa1b85187a8b575b381b3b583b183b873b563b372b362a15281526532b132713251322130) = box12112_4_gram327_run0 :=
  box12112_4_gram327_run0_eq

def box12112_4_gram327 : Tree 12 := .close 19 0x51baa1b85187a8b575b381b3b583b183b873b563b372b362a15281526532b132713251322130
private theorem box12112_4_gram327_checked : box12112_4_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram327_run (by decide +kernel)

private def box12112_4_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram326_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172a152b13251322130))).map Grid.toRows)
private def box12112_4_gram328_run0 : Option (Grid 12) := box12112_4_gram328_run0Rows.map Grid.ofRows
private theorem box12112_4_gram328_run0_eq : (box12112_4_gram326_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172a152b13251322130)) = box12112_4_gram328_run0 := by decide +kernel

private theorem box12112_4_gram328_run : box12112_4_gram326_right.bind (run row12112Orientation.signs 7 0xb1a5a1949172a152b13251322130) = box12112_4_gram328_run0 :=
  box12112_4_gram328_run0_eq

def box12112_4_gram328 : Tree 12 := .close 7 0xb1a5a1949172a152b13251322130
private theorem box12112_4_gram328_checked : box12112_4_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram328_run (by decide +kernel)

def box12112_4_gram326 : Tree 12 := .split 72 0xa2b8728572b3b8737563b26376b2b372728572b37563b26376b2b372b362728572b37563b26376b2b372b362a8b5728572b37563b26376b2b372b362728572b37563b263516351b2b372b362b132728576b3b5637563b263b372728576b3b263b372b36275b87285b873b5637563b26376b2b372b36272857563b26376b2b372b263b372b362b263b372b3627285b263 2 3 (31168712773726) box12112_4_gram327 box12112_4_gram328
private theorem box12112_4_gram326_checked : box12112_4_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram326_run box12112_4_gram326_left_eq box12112_4_gram326_right_eq box12112_4_gram327_checked box12112_4_gram328_checked

def box12112_4_gram324 : Tree 12 := .split 6 0x7563b3877683b87365326132 2 8 (-181091730033101) box12112_4_gram325 box12112_4_gram326
private theorem box12112_4_gram324_checked : box12112_4_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram324_run box12112_4_gram324_left_eq box12112_4_gram324_right_eq box12112_4_gram325_checked box12112_4_gram326_checked

private def box12112_4_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram323_right.bind (run row12112Orientation.signs 32 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b36253b8a3b7b387b873b563b263b3626532a7b8b387b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_4_gram329_run0 : Option (Grid 12) := box12112_4_gram329_run0Rows.map Grid.ofRows
private theorem box12112_4_gram329_run0_eq : (box12112_4_gram323_right.bind (run row12112Orientation.signs 32 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b36253b8a3b7b387b873b563b263b3626532a7b8b387b873b263b362b387b873b263b362b387b873b263b362)) = box12112_4_gram329_run0 := by decide +kernel

private def box12112_4_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram329_run0.bind (run row12112Orientation.signs 32 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387))).map Grid.toRows)
private def box12112_4_gram329_run32 : Option (Grid 12) := box12112_4_gram329_run32Rows.map Grid.ofRows
private theorem box12112_4_gram329_run32_eq : (box12112_4_gram329_run0.bind (run row12112Orientation.signs 32 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387)) = box12112_4_gram329_run32 := by decide +kernel

private def box12112_4_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram329_run32.bind (run row12112Orientation.signs 19 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873))).map Grid.toRows)
private def box12112_4_gram329_run64 : Option (Grid 12) := box12112_4_gram329_run64Rows.map Grid.ofRows
private theorem box12112_4_gram329_run64_eq : (box12112_4_gram329_run32.bind (run row12112Orientation.signs 19 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873)) = box12112_4_gram329_run64 := by decide +kernel

private theorem box12112_4_gram329_run : box12112_4_gram323_right.bind (run row12112Orientation.signs 83 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b36253b8a3b7b387b873b563b263b3626532a7b8b387b873b263b362b387b873b263b362b387b873b263b362) = box12112_4_gram329_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b36253b8a3b7b387b873b563b263b3626532a7b8b387b873b263b362b387b873b263b362b387b873b263b362 box12112_4_gram329_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387 box12112_4_gram329_run32_eq (box12112_4_gram329_run64_eq))

private def box12112_4_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram329_run64 0 0 2 8 (-181091730033101) false).map Grid.toRows)
private def box12112_4_gram329_left : Option (Grid 12) := box12112_4_gram329_leftRows.map Grid.ofRows
private theorem box12112_4_gram329_left_eq : splitChild? row12112Orientation.signs box12112_4_gram329_run64 0 0 2 8 (-181091730033101) false = box12112_4_gram329_left := by decide +kernel

private def box12112_4_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram329_run64 0 0 2 8 (-181091730033101) true).map Grid.toRows)
private def box12112_4_gram329_right : Option (Grid 12) := box12112_4_gram329_rightRows.map Grid.ofRows
private theorem box12112_4_gram329_right_eq : splitChild? row12112Orientation.signs box12112_4_gram329_run64 0 0 2 8 (-181091730033101) true = box12112_4_gram329_right := by decide +kernel

private def box12112_4_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram329_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_4_gram330_run0 : Option (Grid 12) := box12112_4_gram330_run0Rows.map Grid.ofRows
private theorem box12112_4_gram330_run0_eq : (box12112_4_gram329_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_4_gram330_run0 := by decide +kernel

private theorem box12112_4_gram330_run : box12112_4_gram329_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_4_gram330_run0 :=
  box12112_4_gram330_run0_eq

def box12112_4_gram330 : Tree 12 := .close 1 0x5283
private theorem box12112_4_gram330_checked : box12112_4_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram330_run (by decide +kernel)

private def box12112_4_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram329_right.bind (run row12112Orientation.signs 16 0xb17371b2b1a2b372a1327132a3212130a2b832b7728572b3a253a3b2b132a321))).map Grid.toRows)
private def box12112_4_gram331_run0 : Option (Grid 12) := box12112_4_gram331_run0Rows.map Grid.ofRows
private theorem box12112_4_gram331_run0_eq : (box12112_4_gram329_right.bind (run row12112Orientation.signs 16 0xb17371b2b1a2b372a1327132a3212130a2b832b7728572b3a253a3b2b132a321)) = box12112_4_gram331_run0 := by decide +kernel

private theorem box12112_4_gram331_run : box12112_4_gram329_right.bind (run row12112Orientation.signs 16 0xb17371b2b1a2b372a1327132a3212130a2b832b7728572b3a253a3b2b132a321) = box12112_4_gram331_run0 :=
  box12112_4_gram331_run0_eq

def box12112_4_gram331 : Tree 12 := .close 16 0xb17371b2b1a2b372a1327132a3212130a2b832b7728572b3a253a3b2b132a321
private theorem box12112_4_gram331_checked : box12112_4_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram331_run (by decide +kernel)

def box12112_4_gram329 : Tree 12 := .split 83 0xa253a321a3b8a8b5b583b873b563a253b372b362a132a3b853b8a2b8a8b5a3b57285b583b873b5637563b263a253b372b362728576b37563b263b3626532a3b853b8b387a8b576b3b583b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b362653253b8b387b873b563b263b36253b8a3b7b387b873b563b263b3626532a7b8b387b873b263b362b387b873b263b362b387b873b263b362 2 8 (-181091730033101) box12112_4_gram330 box12112_4_gram331
private theorem box12112_4_gram329_checked : box12112_4_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram329_run box12112_4_gram329_left_eq box12112_4_gram329_right_eq box12112_4_gram330_checked box12112_4_gram331_checked

def box12112_4_gram323 : Tree 12 := .split 7 0xb173b387b873b362b26372832130 3 6 (83676461988377) box12112_4_gram324 box12112_4_gram329
private theorem box12112_4_gram323_checked : box12112_4_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram323_run box12112_4_gram323_left_eq box12112_4_gram323_right_eq box12112_4_gram324_checked box12112_4_gram329_checked

private def box12112_4_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram322_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_4_gram332_run0 : Option (Grid 12) := box12112_4_gram332_run0Rows.map Grid.ofRows
private theorem box12112_4_gram332_run0_eq : (box12112_4_gram322_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_4_gram332_run0 := by decide +kernel

private theorem box12112_4_gram332_run : box12112_4_gram322_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_4_gram332_run0 :=
  box12112_4_gram332_run0_eq

def box12112_4_gram332 : Tree 12 := .close 1 0x8032
private theorem box12112_4_gram332_checked : box12112_4_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram332_run (by decide +kernel)

def box12112_4_gram322 : Tree 12 := .split 1 0x8652 2 3 (46583895623567) box12112_4_gram323 box12112_4_gram332
private theorem box12112_4_gram322_checked : box12112_4_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram322_run box12112_4_gram322_left_eq box12112_4_gram322_right_eq box12112_4_gram323_checked box12112_4_gram332_checked

private def box12112_4_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram321_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_4_gram333_run0 : Option (Grid 12) := box12112_4_gram333_run0Rows.map Grid.ofRows
private theorem box12112_4_gram333_run0_eq : (box12112_4_gram321_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_4_gram333_run0 := by decide +kernel

private theorem box12112_4_gram333_run : box12112_4_gram321_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_4_gram333_run0 :=
  box12112_4_gram333_run0_eq

private def box12112_4_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram333_run0 0 0 2 3 (46583895623567) false).map Grid.toRows)
private def box12112_4_gram333_left : Option (Grid 12) := box12112_4_gram333_leftRows.map Grid.ofRows
private theorem box12112_4_gram333_left_eq : splitChild? row12112Orientation.signs box12112_4_gram333_run0 0 0 2 3 (46583895623567) false = box12112_4_gram333_left := by decide +kernel

private def box12112_4_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram333_run0 0 0 2 3 (46583895623567) true).map Grid.toRows)
private def box12112_4_gram333_right : Option (Grid 12) := box12112_4_gram333_rightRows.map Grid.ofRows
private theorem box12112_4_gram333_right_eq : splitChild? row12112Orientation.signs box12112_4_gram333_run0 0 0 2 3 (46583895623567) true = box12112_4_gram333_right := by decide +kernel

private def box12112_4_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram333_left.bind (run row12112Orientation.signs 9 0xb173b263b387b873b387b873b362b2632130))).map Grid.toRows)
private def box12112_4_gram334_run0 : Option (Grid 12) := box12112_4_gram334_run0Rows.map Grid.ofRows
private theorem box12112_4_gram334_run0_eq : (box12112_4_gram333_left.bind (run row12112Orientation.signs 9 0xb173b263b387b873b387b873b362b2632130)) = box12112_4_gram334_run0 := by decide +kernel

private theorem box12112_4_gram334_run : box12112_4_gram333_left.bind (run row12112Orientation.signs 9 0xb173b263b387b873b387b873b362b2632130) = box12112_4_gram334_run0 :=
  box12112_4_gram334_run0_eq

private def box12112_4_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram334_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram334_left : Option (Grid 12) := box12112_4_gram334_leftRows.map Grid.ofRows
private theorem box12112_4_gram334_left_eq : splitChild? row12112Orientation.signs box12112_4_gram334_run0 0 0 3 6 (83676461988377) false = box12112_4_gram334_left := by decide +kernel

private def box12112_4_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram334_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram334_right : Option (Grid 12) := box12112_4_gram334_rightRows.map Grid.ofRows
private theorem box12112_4_gram334_right_eq : splitChild? row12112Orientation.signs box12112_4_gram334_run0 0 0 3 6 (83676461988377) true = box12112_4_gram334_right := by decide +kernel

private def box12112_4_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram334_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2b372b172728582b3b873b5637563b2637263b372728576b3b372b362b13275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532))).map Grid.toRows)
private def box12112_4_gram335_run0 : Option (Grid 12) := box12112_4_gram335_run0Rows.map Grid.ofRows
private theorem box12112_4_gram335_run0_eq : (box12112_4_gram334_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2b372b172728582b3b873b5637563b2637263b372728576b3b372b362b13275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532)) = box12112_4_gram335_run0 := by decide +kernel

private def box12112_4_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram335_run0.bind (run row12112Orientation.signs 17 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2))).map Grid.toRows)
private def box12112_4_gram335_run32 : Option (Grid 12) := box12112_4_gram335_run32Rows.map Grid.ofRows
private theorem box12112_4_gram335_run32_eq : (box12112_4_gram335_run0.bind (run row12112Orientation.signs 17 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2)) = box12112_4_gram335_run32 := by decide +kernel

private theorem box12112_4_gram335_run : box12112_4_gram334_left.bind (run row12112Orientation.signs 49 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2b372b172728582b3b873b5637563b2637263b372728576b3b372b362b13275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532) = box12112_4_gram335_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2b372b172728582b3b873b5637563b2637263b372728576b3b372b362b13275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532 box12112_4_gram335_run0_eq (box12112_4_gram335_run32_eq)

def box12112_4_gram335 : Tree 12 := .close 49 0x21a5a1949172a152713251322130a2b832b6a8b5728582b372b3b873b563b26351b2b372b172728582b3b873b5637563b2637263b372728576b3b372b362b13275b8b873b563b263b372b36272857563b2637263b372728576837563b26372636532
private theorem box12112_4_gram335_checked : box12112_4_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram334_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram335_run (by decide +kernel)

private def box12112_4_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram334_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_4_gram336_run0 : Option (Grid 12) := box12112_4_gram336_run0Rows.map Grid.ofRows
private theorem box12112_4_gram336_run0_eq : (box12112_4_gram334_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532)) = box12112_4_gram336_run0 := by decide +kernel

private theorem box12112_4_gram336_run : box12112_4_gram334_right.bind (run row12112Orientation.signs 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532) = box12112_4_gram336_run0 :=
  box12112_4_gram336_run0_eq

def box12112_4_gram336 : Tree 12 := .close 20 0xb273b263b372b36232b7728582b372b3b8737563b263b372b362728576837563b2637263b3626532
private theorem box12112_4_gram336_checked : box12112_4_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram336_run (by decide +kernel)

def box12112_4_gram334 : Tree 12 := .split 9 0xb173b263b387b873b387b873b362b2632130 3 6 (83676461988377) box12112_4_gram335 box12112_4_gram336
private theorem box12112_4_gram334_checked : box12112_4_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram334_run box12112_4_gram334_left_eq box12112_4_gram334_right_eq box12112_4_gram335_checked box12112_4_gram336_checked

private def box12112_4_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram333_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130))).map Grid.toRows)
private def box12112_4_gram337_run0 : Option (Grid 12) := box12112_4_gram337_run0Rows.map Grid.ofRows
private theorem box12112_4_gram337_run0_eq : (box12112_4_gram333_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130)) = box12112_4_gram337_run0 := by decide +kernel

private theorem box12112_4_gram337_run : box12112_4_gram333_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130) = box12112_4_gram337_run0 :=
  box12112_4_gram337_run0_eq

private def box12112_4_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram337_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram337_left : Option (Grid 12) := box12112_4_gram337_leftRows.map Grid.ofRows
private theorem box12112_4_gram337_left_eq : splitChild? row12112Orientation.signs box12112_4_gram337_run0 0 0 3 6 (83676461988377) false = box12112_4_gram337_left := by decide +kernel

private def box12112_4_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram337_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram337_right : Option (Grid 12) := box12112_4_gram337_rightRows.map Grid.ofRows
private theorem box12112_4_gram337_right_eq : splitChild? row12112Orientation.signs box12112_4_gram337_run0 0 0 3 6 (83676461988377) true = box12112_4_gram337_right := by decide +kernel

private def box12112_4_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram337_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_4_gram338_run0 : Option (Grid 12) := box12112_4_gram338_run0Rows.map Grid.ofRows
private theorem box12112_4_gram338_run0_eq : (box12112_4_gram337_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_4_gram338_run0 := by decide +kernel

private theorem box12112_4_gram338_run : box12112_4_gram337_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_4_gram338_run0 :=
  box12112_4_gram338_run0_eq

private def box12112_4_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram338_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram338_left : Option (Grid 12) := box12112_4_gram338_leftRows.map Grid.ofRows
private theorem box12112_4_gram338_left_eq : splitChild? row12112Orientation.signs box12112_4_gram338_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram338_left := by decide +kernel

private def box12112_4_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram338_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram338_right : Option (Grid 12) := box12112_4_gram338_rightRows.map Grid.ofRows
private theorem box12112_4_gram338_right_eq : splitChild? row12112Orientation.signs box12112_4_gram338_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram338_right := by decide +kernel

private def box12112_4_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram338_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b37275217285b263b372b263b37275217285b263b372b263b372b16275217285b2637283))).map Grid.toRows)
private def box12112_4_gram339_run0 : Option (Grid 12) := box12112_4_gram339_run0Rows.map Grid.ofRows
private theorem box12112_4_gram339_run0_eq : (box12112_4_gram338_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b37275217285b263b372b263b37275217285b263b372b263b372b16275217285b2637283)) = box12112_4_gram339_run0 := by decide +kernel

private theorem box12112_4_gram339_run : box12112_4_gram338_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b37275217285b263b372b263b37275217285b263b372b263b372b16275217285b2637283) = box12112_4_gram339_run0 :=
  box12112_4_gram339_run0_eq

private def box12112_4_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram339_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram339_left : Option (Grid 12) := box12112_4_gram339_leftRows.map Grid.ofRows
private theorem box12112_4_gram339_left_eq : splitChild? row12112Orientation.signs box12112_4_gram339_run0 0 0 2 3 (61999078473407) false = box12112_4_gram339_left := by decide +kernel

private def box12112_4_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram339_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram339_right : Option (Grid 12) := box12112_4_gram339_rightRows.map Grid.ofRows
private theorem box12112_4_gram339_right_eq : splitChild? row12112Orientation.signs box12112_4_gram339_run0 0 0 2 3 (61999078473407) true = box12112_4_gram339_right := by decide +kernel

private def box12112_4_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram339_left.bind (run row12112Orientation.signs 27 0x91a491838173a1b271b2b1729362a152a2b172b1a251b1a57285a194b563b263b3729162815275326532b13281326132513292712130))).map Grid.toRows)
private def box12112_4_gram340_run0 : Option (Grid 12) := box12112_4_gram340_run0Rows.map Grid.ofRows
private theorem box12112_4_gram340_run0_eq : (box12112_4_gram339_left.bind (run row12112Orientation.signs 27 0x91a491838173a1b271b2b1729362a152a2b172b1a251b1a57285a194b563b263b3729162815275326532b13281326132513292712130)) = box12112_4_gram340_run0 := by decide +kernel

private theorem box12112_4_gram340_run : box12112_4_gram339_left.bind (run row12112Orientation.signs 27 0x91a491838173a1b271b2b1729362a152a2b172b1a251b1a57285a194b563b263b3729162815275326532b13281326132513292712130) = box12112_4_gram340_run0 :=
  box12112_4_gram340_run0_eq

def box12112_4_gram340 : Tree 12 := .close 27 0x91a491838173a1b271b2b1729362a152a2b172b1a251b1a57285a194b563b263b3729162815275326532b13281326132513292712130
private theorem box12112_4_gram340_checked : box12112_4_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram340_run (by decide +kernel)

private def box12112_4_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram339_right.bind (run row12112Orientation.signs 29 0x21b7b1a57285b583b873b563b2637582b372753272b1b321b1a57285a1947183b563b263b372b172916281526532813261325132927175212130))).map Grid.toRows)
private def box12112_4_gram341_run0 : Option (Grid 12) := box12112_4_gram341_run0Rows.map Grid.ofRows
private theorem box12112_4_gram341_run0_eq : (box12112_4_gram339_right.bind (run row12112Orientation.signs 29 0x21b7b1a57285b583b873b563b2637582b372753272b1b321b1a57285a1947183b563b263b372b172916281526532813261325132927175212130)) = box12112_4_gram341_run0 := by decide +kernel

private theorem box12112_4_gram341_run : box12112_4_gram339_right.bind (run row12112Orientation.signs 29 0x21b7b1a57285b583b873b563b2637582b372753272b1b321b1a57285a1947183b563b263b372b172916281526532813261325132927175212130) = box12112_4_gram341_run0 :=
  box12112_4_gram341_run0_eq

def box12112_4_gram341 : Tree 12 := .close 29 0x21b7b1a57285b583b873b563b2637582b372753272b1b321b1a57285a1947183b563b263b372b172916281526532813261325132927175212130
private theorem box12112_4_gram341_checked : box12112_4_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram341_run (by decide +kernel)

def box12112_4_gram339 : Tree 12 := .split 32 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b37275217285b263b372b263b37275217285b263b372b263b372b16275217285b2637283 2 3 (61999078473407) box12112_4_gram340 box12112_4_gram341
private theorem box12112_4_gram339_checked : box12112_4_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram338_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram339_run box12112_4_gram339_left_eq box12112_4_gram339_right_eq box12112_4_gram340_checked box12112_4_gram341_checked

private def box12112_4_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram338_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285))).map Grid.toRows)
private def box12112_4_gram342_run0 : Option (Grid 12) := box12112_4_gram342_run0Rows.map Grid.ofRows
private theorem box12112_4_gram342_run0_eq : (box12112_4_gram338_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285)) = box12112_4_gram342_run0 := by decide +kernel

private theorem box12112_4_gram342_run : box12112_4_gram338_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285) = box12112_4_gram342_run0 :=
  box12112_4_gram342_run0_eq

private def box12112_4_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram342_run0 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram342_left : Option (Grid 12) := box12112_4_gram342_leftRows.map Grid.ofRows
private theorem box12112_4_gram342_left_eq : splitChild? row12112Orientation.signs box12112_4_gram342_run0 0 0 2 3 (61999078473407) false = box12112_4_gram342_left := by decide +kernel

private def box12112_4_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram342_run0 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram342_right : Option (Grid 12) := box12112_4_gram342_rightRows.map Grid.ofRows
private theorem box12112_4_gram342_right_eq : splitChild? row12112Orientation.signs box12112_4_gram342_run0 0 0 2 3 (61999078473407) true = box12112_4_gram342_right := by decide +kernel

private def box12112_4_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram342_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_4_gram343_run0 : Option (Grid 12) := box12112_4_gram343_run0Rows.map Grid.ofRows
private theorem box12112_4_gram343_run0_eq : (box12112_4_gram342_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b263b372916265326132513292712130)) = box12112_4_gram343_run0 := by decide +kernel

private theorem box12112_4_gram343_run : box12112_4_gram342_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b263b372916265326132513292712130) = box12112_4_gram343_run0 :=
  box12112_4_gram343_run0_eq

def box12112_4_gram343 : Tree 12 := .close 14 0x217371b2b1a5a1947283b563b263b372916265326132513292712130
private theorem box12112_4_gram343_checked : box12112_4_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram343_run (by decide +kernel)

private def box12112_4_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram342_right.bind (run row12112Orientation.signs 30 0x51bab1a5b563a1b2b372b172a152a2b1b321b1a5b563b263b372b172a251b321b1a57285a1947283b5637563b263b372916265326132513292712130))).map Grid.toRows)
private def box12112_4_gram344_run0 : Option (Grid 12) := box12112_4_gram344_run0Rows.map Grid.ofRows
private theorem box12112_4_gram344_run0_eq : (box12112_4_gram342_right.bind (run row12112Orientation.signs 30 0x51bab1a5b563a1b2b372b172a152a2b1b321b1a5b563b263b372b172a251b321b1a57285a1947283b5637563b263b372916265326132513292712130)) = box12112_4_gram344_run0 := by decide +kernel

private theorem box12112_4_gram344_run : box12112_4_gram342_right.bind (run row12112Orientation.signs 30 0x51bab1a5b563a1b2b372b172a152a2b1b321b1a5b563b263b372b172a251b321b1a57285a1947283b5637563b263b372916265326132513292712130) = box12112_4_gram344_run0 :=
  box12112_4_gram344_run0_eq

def box12112_4_gram344 : Tree 12 := .close 30 0x51bab1a5b563a1b2b372b172a152a2b1b321b1a5b563b263b372b172a251b321b1a57285a1947283b5637563b263b372916265326132513292712130
private theorem box12112_4_gram344_checked : box12112_4_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram344_run (by decide +kernel)

def box12112_4_gram342 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b2637285 2 3 (61999078473407) box12112_4_gram343 box12112_4_gram344
private theorem box12112_4_gram342_checked : box12112_4_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram342_run box12112_4_gram342_left_eq box12112_4_gram342_right_eq box12112_4_gram343_checked box12112_4_gram344_checked

def box12112_4_gram338 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-133852244287611) box12112_4_gram339 box12112_4_gram342
private theorem box12112_4_gram338_checked : box12112_4_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram338_run box12112_4_gram338_left_eq box12112_4_gram338_right_eq box12112_4_gram339_checked box12112_4_gram342_checked

private def box12112_4_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram337_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b12072857563b2637263b0637683916265326132))).map Grid.toRows)
private def box12112_4_gram345_run0 : Option (Grid 12) := box12112_4_gram345_run0Rows.map Grid.ofRows
private theorem box12112_4_gram345_run0_eq : (box12112_4_gram337_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b12072857563b2637263b0637683916265326132)) = box12112_4_gram345_run0 := by decide +kernel

private theorem box12112_4_gram345_run : box12112_4_gram337_right.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b12072857563b2637263b0637683916265326132) = box12112_4_gram345_run0 :=
  box12112_4_gram345_run0_eq

private def box12112_4_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram345_run0 0 0 2 8 (-133852244287611) false).map Grid.toRows)
private def box12112_4_gram345_left : Option (Grid 12) := box12112_4_gram345_leftRows.map Grid.ofRows
private theorem box12112_4_gram345_left_eq : splitChild? row12112Orientation.signs box12112_4_gram345_run0 0 0 2 8 (-133852244287611) false = box12112_4_gram345_left := by decide +kernel

private def box12112_4_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram345_run0 0 0 2 8 (-133852244287611) true).map Grid.toRows)
private def box12112_4_gram345_right : Option (Grid 12) := box12112_4_gram345_rightRows.map Grid.ofRows
private theorem box12112_4_gram345_right_eq : splitChild? row12112Orientation.signs box12112_4_gram345_run0 0 0 2 8 (-133852244287611) true = box12112_4_gram345_right := by decide +kernel

private def box12112_4_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram345_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362728575b8b873b563b263b372b362728575b8b873b563b263b372b3627285b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857283))).map Grid.toRows)
private def box12112_4_gram346_run0 : Option (Grid 12) := box12112_4_gram346_run0Rows.map Grid.ofRows
private theorem box12112_4_gram346_run0_eq : (box12112_4_gram345_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362728575b8b873b563b263b372b362728575b8b873b563b263b372b3627285b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857283)) = box12112_4_gram346_run0 := by decide +kernel

private def box12112_4_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram346_run0.bind (run row12112Orientation.signs 22 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362))).map Grid.toRows)
private def box12112_4_gram346_run32 : Option (Grid 12) := box12112_4_gram346_run32Rows.map Grid.ofRows
private theorem box12112_4_gram346_run32_eq : (box12112_4_gram346_run0.bind (run row12112Orientation.signs 22 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362)) = box12112_4_gram346_run32 := by decide +kernel

private theorem box12112_4_gram346_run : box12112_4_gram345_left.bind (run row12112Orientation.signs 54 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362728575b8b873b563b263b372b362728575b8b873b563b263b372b3627285b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857283) = box12112_4_gram346_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362728575b8b873b563b263b372b362728575b8b873b563b263b372b3627285b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857283 box12112_4_gram346_run0_eq (box12112_4_gram346_run32_eq)

private def box12112_4_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram346_run32 0 0 2 3 (61999078473407) false).map Grid.toRows)
private def box12112_4_gram346_left : Option (Grid 12) := box12112_4_gram346_leftRows.map Grid.ofRows
private theorem box12112_4_gram346_left_eq : splitChild? row12112Orientation.signs box12112_4_gram346_run32 0 0 2 3 (61999078473407) false = box12112_4_gram346_left := by decide +kernel

private def box12112_4_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram346_run32 0 0 2 3 (61999078473407) true).map Grid.toRows)
private def box12112_4_gram346_right : Option (Grid 12) := box12112_4_gram346_rightRows.map Grid.ofRows
private theorem box12112_4_gram346_right_eq : splitChild? row12112Orientation.signs box12112_4_gram346_run32 0 0 2 3 (61999078473407) true = box12112_4_gram346_right := by decide +kernel

private def box12112_4_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram346_left.bind (run row12112Orientation.signs 14 0xb1a5a194b583b873b563b372b172b3629162a1527132613251322130))).map Grid.toRows)
private def box12112_4_gram347_run0 : Option (Grid 12) := box12112_4_gram347_run0Rows.map Grid.ofRows
private theorem box12112_4_gram347_run0_eq : (box12112_4_gram346_left.bind (run row12112Orientation.signs 14 0xb1a5a194b583b873b563b372b172b3629162a1527132613251322130)) = box12112_4_gram347_run0 := by decide +kernel

private theorem box12112_4_gram347_run : box12112_4_gram346_left.bind (run row12112Orientation.signs 14 0xb1a5a194b583b873b563b372b172b3629162a1527132613251322130) = box12112_4_gram347_run0 :=
  box12112_4_gram347_run0_eq

def box12112_4_gram347 : Tree 12 := .close 14 0xb1a5a194b583b873b563b372b172b3629162a1527132613251322130
private theorem box12112_4_gram347_checked : box12112_4_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram347_run (by decide +kernel)

private def box12112_4_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram346_right.bind (run row12112Orientation.signs 24 0xb27172512130321051ba21b7b1a57285a19472837183b5637563b263b372b172b3629162a15281526532813251322130))).map Grid.toRows)
private def box12112_4_gram348_run0 : Option (Grid 12) := box12112_4_gram348_run0Rows.map Grid.ofRows
private theorem box12112_4_gram348_run0_eq : (box12112_4_gram346_right.bind (run row12112Orientation.signs 24 0xb27172512130321051ba21b7b1a57285a19472837183b5637563b263b372b172b3629162a15281526532813251322130)) = box12112_4_gram348_run0 := by decide +kernel

private theorem box12112_4_gram348_run : box12112_4_gram346_right.bind (run row12112Orientation.signs 24 0xb27172512130321051ba21b7b1a57285a19472837183b5637563b263b372b172b3629162a15281526532813251322130) = box12112_4_gram348_run0 :=
  box12112_4_gram348_run0_eq

def box12112_4_gram348 : Tree 12 := .close 24 0xb27172512130321051ba21b7b1a57285a19472837183b5637563b263b372b172b3629162a15281526532813251322130
private theorem box12112_4_gram348_checked : box12112_4_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram348_run (by decide +kernel)

def box12112_4_gram346 : Tree 12 := .split 54 0xa2b8a8b5728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362728575b8b873b563b263b372b362728575b8b873b563b263b372b3627285b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b36272857283 2 3 (61999078473407) box12112_4_gram347 box12112_4_gram348
private theorem box12112_4_gram346_checked : box12112_4_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram346_run box12112_4_gram346_left_eq box12112_4_gram346_right_eq box12112_4_gram347_checked box12112_4_gram348_checked

private def box12112_4_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram345_right.bind (run row12112Orientation.signs 32 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372))).map Grid.toRows)
private def box12112_4_gram349_run0 : Option (Grid 12) := box12112_4_gram349_run0Rows.map Grid.ofRows
private theorem box12112_4_gram349_run0_eq : (box12112_4_gram345_right.bind (run row12112Orientation.signs 32 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372)) = box12112_4_gram349_run0 := by decide +kernel

private def box12112_4_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram349_run0.bind (run row12112Orientation.signs 27 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362))).map Grid.toRows)
private def box12112_4_gram349_run32 : Option (Grid 12) := box12112_4_gram349_run32Rows.map Grid.ofRows
private theorem box12112_4_gram349_run32_eq : (box12112_4_gram349_run0.bind (run row12112Orientation.signs 27 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362)) = box12112_4_gram349_run32 := by decide +kernel

private theorem box12112_4_gram349_run : box12112_4_gram345_right.bind (run row12112Orientation.signs 59 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372) = box12112_4_gram349_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372 box12112_4_gram349_run0_eq (box12112_4_gram349_run32_eq)

def box12112_4_gram349 : Tree 12 := .close 59 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b873b5637563b2637263b372b362a152a2b8a8b5728576b3b873b2637263b372b36275b8728576b3b873b563b2637263b372b36275b876b3b873b563b263b372b362b263b372b3627285b263b372
private theorem box12112_4_gram349_checked : box12112_4_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram349_run (by decide +kernel)

def box12112_4_gram345 : Tree 12 := .split 28 0xb263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b263b372b362b12072857563b2637263b0637683916265326132 2 8 (-133852244287611) box12112_4_gram346 box12112_4_gram349
private theorem box12112_4_gram345_checked : box12112_4_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram345_run box12112_4_gram345_left_eq box12112_4_gram345_right_eq box12112_4_gram346_checked box12112_4_gram349_checked

def box12112_4_gram337 : Tree 12 := .split 9 0x513292715120728350636532603272302130 3 6 (83676461988377) box12112_4_gram338 box12112_4_gram345
private theorem box12112_4_gram337_checked : box12112_4_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram337_run box12112_4_gram337_left_eq box12112_4_gram337_right_eq box12112_4_gram338_checked box12112_4_gram345_checked

def box12112_4_gram333 : Tree 12 := .split 1 0x6582 2 3 (46583895623567) box12112_4_gram334 box12112_4_gram337
private theorem box12112_4_gram333_checked : box12112_4_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram333_run box12112_4_gram333_left_eq box12112_4_gram333_right_eq box12112_4_gram334_checked box12112_4_gram337_checked

def box12112_4_gram321 : Tree 12 := .split 1 0x6130 2 8 (-157471987160356) box12112_4_gram322 box12112_4_gram333
theorem box12112_4_gram321_checked : box12112_4_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram321_run box12112_4_gram321_left_eq box12112_4_gram321_right_eq box12112_4_gram322_checked box12112_4_gram333_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
