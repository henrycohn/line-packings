module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box12.Bounds

/-! # Gram checks for row 12268 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram2_left.bind (run row12268Orientation.signs 16 0x92b686b282b5b28582b5b285617363b782b5b685b28564ba64b965b782b6b386))).map Grid.toRows)
private def box12268_12_gram3_run0 : Option (Grid 12) := box12268_12_gram3_run0Rows.map Grid.ofRows
private theorem box12268_12_gram3_run0_eq : (box12268_12_gram2_left.bind (run row12268Orientation.signs 16 0x92b686b282b5b28582b5b285617363b782b5b685b28564ba64b965b782b6b386)) = box12268_12_gram3_run0 := by decide +kernel

private theorem box12268_12_gram3_run : box12268_12_gram2_left.bind (run row12268Orientation.signs 16 0x92b686b282b5b28582b5b285617363b782b5b685b28564ba64b965b782b6b386) = box12268_12_gram3_run0 :=
  box12268_12_gram3_run0_eq

private def box12268_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram3_run0 0 0 6 8 (-60880377984985) false).map Grid.toRows)
private def box12268_12_gram3_left : Option (Grid 12) := box12268_12_gram3_leftRows.map Grid.ofRows
private theorem box12268_12_gram3_left_eq : splitChild? row12268Orientation.signs box12268_12_gram3_run0 0 0 6 8 (-60880377984985) false = box12268_12_gram3_left := by decide +kernel

private def box12268_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram3_run0 0 0 6 8 (-60880377984985) true).map Grid.toRows)
private def box12268_12_gram3_right : Option (Grid 12) := box12268_12_gram3_rightRows.map Grid.ofRows
private theorem box12268_12_gram3_right_eq : splitChild? row12268Orientation.signs box12268_12_gram3_run0 0 0 6 8 (-60880377984985) true = box12268_12_gram3_right := by decide +kernel

private def box12268_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram3_left.bind (run row12268Orientation.signs 26 0x21a7a7b6a2b672b6b285a1947263a9b291b2b1a2b982b682b162a142b1326132213032b863b792b682b6b2964296b3869286b682))).map Grid.toRows)
private def box12268_12_gram4_run0 : Option (Grid 12) := box12268_12_gram4_run0Rows.map Grid.ofRows
private theorem box12268_12_gram4_run0_eq : (box12268_12_gram3_left.bind (run row12268Orientation.signs 26 0x21a7a7b6a2b672b6b285a1947263a9b291b2b1a2b982b682b162a142b1326132213032b863b792b682b6b2964296b3869286b682)) = box12268_12_gram4_run0 := by decide +kernel

private theorem box12268_12_gram4_run : box12268_12_gram3_left.bind (run row12268Orientation.signs 26 0x21a7a7b6a2b672b6b285a1947263a9b291b2b1a2b982b682b162a142b1326132213032b863b792b682b6b2964296b3869286b682) = box12268_12_gram4_run0 :=
  box12268_12_gram4_run0_eq

def box12268_12_gram4 : Tree 12 := .close 26 0x21a7a7b6a2b672b6b285a1947263a9b291b2b1a2b982b682b162a142b1326132213032b863b792b682b6b2964296b3869286b682
private theorem box12268_12_gram4_checked : box12268_12_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram4_run (by decide +kernel)

private theorem box12268_12_gram5_run : box12268_12_gram3_right.bind (run row12268Orientation.signs 0 0x0) = box12268_12_gram3_right :=
  run_from_zero row12268Orientation.signs 0 box12268_12_gram3_right

private def box12268_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram3_right 0 0 6 11 (-145146555485832) false).map Grid.toRows)
private def box12268_12_gram5_left : Option (Grid 12) := box12268_12_gram5_leftRows.map Grid.ofRows
private theorem box12268_12_gram5_left_eq : splitChild? row12268Orientation.signs box12268_12_gram3_right 0 0 6 11 (-145146555485832) false = box12268_12_gram5_left := by decide +kernel

private def box12268_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram3_right 0 0 6 11 (-145146555485832) true).map Grid.toRows)
private def box12268_12_gram5_right : Option (Grid 12) := box12268_12_gram5_rightRows.map Grid.ofRows
private theorem box12268_12_gram5_right_eq : splitChild? row12268Orientation.signs box12268_12_gram3_right 0 0 6 11 (-145146555485832) true = box12268_12_gram5_right := by decide +kernel

private def box12268_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram5_left.bind (run row12268Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box12268_12_gram6_run0 : Option (Grid 12) := box12268_12_gram6_run0Rows.map Grid.ofRows
private theorem box12268_12_gram6_run0_eq : (box12268_12_gram5_left.bind (run row12268Orientation.signs 1 0x82b6)) = box12268_12_gram6_run0 := by decide +kernel

private theorem box12268_12_gram6_run : box12268_12_gram5_left.bind (run row12268Orientation.signs 1 0x82b6) = box12268_12_gram6_run0 :=
  box12268_12_gram6_run0_eq

def box12268_12_gram6 : Tree 12 := .close 1 0x82b6
private theorem box12268_12_gram6_checked : box12268_12_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram6_run (by decide +kernel)

private def box12268_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram5_right.bind (run row12268Orientation.signs 3 0x74a6a3b7a7b6))).map Grid.toRows)
private def box12268_12_gram7_run0 : Option (Grid 12) := box12268_12_gram7_run0Rows.map Grid.ofRows
private theorem box12268_12_gram7_run0_eq : (box12268_12_gram5_right.bind (run row12268Orientation.signs 3 0x74a6a3b7a7b6)) = box12268_12_gram7_run0 := by decide +kernel

private theorem box12268_12_gram7_run : box12268_12_gram5_right.bind (run row12268Orientation.signs 3 0x74a6a3b7a7b6) = box12268_12_gram7_run0 :=
  box12268_12_gram7_run0_eq

private def box12268_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram7_run0 0 0 6 8 (-43734269734722) false).map Grid.toRows)
private def box12268_12_gram7_left : Option (Grid 12) := box12268_12_gram7_leftRows.map Grid.ofRows
private theorem box12268_12_gram7_left_eq : splitChild? row12268Orientation.signs box12268_12_gram7_run0 0 0 6 8 (-43734269734722) false = box12268_12_gram7_left := by decide +kernel

private def box12268_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram7_run0 0 0 6 8 (-43734269734722) true).map Grid.toRows)
private def box12268_12_gram7_right : Option (Grid 12) := box12268_12_gram7_rightRows.map Grid.ofRows
private theorem box12268_12_gram7_right_eq : splitChild? row12268Orientation.signs box12268_12_gram7_run0 0 0 6 8 (-43734269734722) true = box12268_12_gram7_right := by decide +kernel

private def box12268_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram7_left.bind (run row12268Orientation.signs 22 0xa1949174a9b291b2b1a2a142b132a1323241213043a64296a386a2869286328682b5b28563b782b6a986b386))).map Grid.toRows)
private def box12268_12_gram8_run0 : Option (Grid 12) := box12268_12_gram8_run0Rows.map Grid.ofRows
private theorem box12268_12_gram8_run0_eq : (box12268_12_gram7_left.bind (run row12268Orientation.signs 22 0xa1949174a9b291b2b1a2a142b132a1323241213043a64296a386a2869286328682b5b28563b782b6a986b386)) = box12268_12_gram8_run0 := by decide +kernel

private theorem box12268_12_gram8_run : box12268_12_gram7_left.bind (run row12268Orientation.signs 22 0xa1949174a9b291b2b1a2a142b132a1323241213043a64296a386a2869286328682b5b28563b782b6a986b386) = box12268_12_gram8_run0 :=
  box12268_12_gram8_run0_eq

def box12268_12_gram8 : Tree 12 := .close 22 0xa1949174a9b291b2b1a2a142b132a1323241213043a64296a386a2869286328682b5b28563b782b6a986b386
private theorem box12268_12_gram8_checked : box12268_12_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram8_run (by decide +kernel)

private def box12268_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram7_right.bind (run row12268Orientation.signs 3 0x43a6a986a386))).map Grid.toRows)
private def box12268_12_gram9_run0 : Option (Grid 12) := box12268_12_gram9_run0Rows.map Grid.ofRows
private theorem box12268_12_gram9_run0_eq : (box12268_12_gram7_right.bind (run row12268Orientation.signs 3 0x43a6a986a386)) = box12268_12_gram9_run0 := by decide +kernel

private theorem box12268_12_gram9_run : box12268_12_gram7_right.bind (run row12268Orientation.signs 3 0x43a6a986a386) = box12268_12_gram9_run0 :=
  box12268_12_gram9_run0_eq

private def box12268_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram9_run0 0 0 6 11 (-130140397319254) false).map Grid.toRows)
private def box12268_12_gram9_left : Option (Grid 12) := box12268_12_gram9_leftRows.map Grid.ofRows
private theorem box12268_12_gram9_left_eq : splitChild? row12268Orientation.signs box12268_12_gram9_run0 0 0 6 11 (-130140397319254) false = box12268_12_gram9_left := by decide +kernel

private def box12268_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_12_gram9_run0 0 0 6 11 (-130140397319254) true).map Grid.toRows)
private def box12268_12_gram9_right : Option (Grid 12) := box12268_12_gram9_rightRows.map Grid.ofRows
private theorem box12268_12_gram9_right_eq : splitChild? row12268Orientation.signs box12268_12_gram9_run0 0 0 6 11 (-130140397319254) true = box12268_12_gram9_right := by decide +kernel

private def box12268_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram9_left.bind (run row12268Orientation.signs 12 0x304143a6a375a563a5b264ba64b965b853b863b7a7b6b386))).map Grid.toRows)
private def box12268_12_gram10_run0 : Option (Grid 12) := box12268_12_gram10_run0Rows.map Grid.ofRows
private theorem box12268_12_gram10_run0_eq : (box12268_12_gram9_left.bind (run row12268Orientation.signs 12 0x304143a6a375a563a5b264ba64b965b853b863b7a7b6b386)) = box12268_12_gram10_run0 := by decide +kernel

private theorem box12268_12_gram10_run : box12268_12_gram9_left.bind (run row12268Orientation.signs 12 0x304143a6a375a563a5b264ba64b965b853b863b7a7b6b386) = box12268_12_gram10_run0 :=
  box12268_12_gram10_run0_eq

def box12268_12_gram10 : Tree 12 := .close 12 0x304143a6a375a563a5b264ba64b965b853b863b7a7b6b386
private theorem box12268_12_gram10_checked : box12268_12_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_12_gram10_run (by decide +kernel)

private def box12268_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram9_right.bind (run row12268Orientation.signs 32 0x312032a421a4a17442a37453a342423121304310321021b9b19843b75497b197a197b194a974917474534031431054974031431081734031431054ba87a674a643a64296a5869586a286403165b853b8a3b7a8b6a7b692b6b4a6b386))).map Grid.toRows)
private def box12268_12_gram11_run0 : Option (Grid 12) := box12268_12_gram11_run0Rows.map Grid.ofRows
private theorem box12268_12_gram11_run0_eq : (box12268_12_gram9_right.bind (run row12268Orientation.signs 32 0x312032a421a4a17442a37453a342423121304310321021b9b19843b75497b197a197b194a974917474534031431054974031431081734031431054ba87a674a643a64296a5869586a286403165b853b8a3b7a8b6a7b692b6b4a6b386)) = box12268_12_gram11_run0 := by decide +kernel

private def box12268_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_12_gram11_run0.bind (run row12268Orientation.signs 14 0x312032a421a4a17442a37453a342423121304310321021b9b19843b7))).map Grid.toRows)
private def box12268_12_gram11_run32 : Option (Grid 12) := box12268_12_gram11_run32Rows.map Grid.ofRows
private theorem box12268_12_gram11_run32_eq : (box12268_12_gram11_run0.bind (run row12268Orientation.signs 14 0x312032a421a4a17442a37453a342423121304310321021b9b19843b7)) = box12268_12_gram11_run32 := by decide +kernel

private theorem box12268_12_gram11_run : box12268_12_gram9_right.bind (run row12268Orientation.signs 46 0x312032a421a4a17442a37453a342423121304310321021b9b19843b75497b197a197b194a974917474534031431054974031431081734031431054ba87a674a643a64296a5869586a286403165b853b8a3b7a8b6a7b692b6b4a6b386) = box12268_12_gram11_run32 :=
  run_from_eq row12268Orientation.signs 32 14 0x312032a421a4a17442a37453a342423121304310321021b9b19843b75497b197a197b194a974917474534031431054974031431081734031431054ba87a674a643a64296a5869586a286403165b853b8a3b7a8b6a7b692b6b4a6b386 box12268_12_gram11_run0_eq (box12268_12_gram11_run32_eq)

def box12268_12_gram11 : Tree 12 := .close 46 0x312032a421a4a17442a37453a342423121304310321021b9b19843b75497b197a197b194a974917474534031431054974031431081734031431054ba87a674a643a64296a5869586a286403165b853b8a3b7a8b6a7b692b6b4a6b386
private theorem box12268_12_gram11_checked : box12268_12_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12268_12_gram11_run (by decide +kernel)

def box12268_12_gram9 : Tree 12 := .split 3 0x43a6a986a386 6 11 (-130140397319254) box12268_12_gram10 box12268_12_gram11
private theorem box12268_12_gram9_checked : box12268_12_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram9_run box12268_12_gram9_left_eq box12268_12_gram9_right_eq box12268_12_gram10_checked box12268_12_gram11_checked

def box12268_12_gram7 : Tree 12 := .split 3 0x74a6a3b7a7b6 6 8 (-43734269734722) box12268_12_gram8 box12268_12_gram9
private theorem box12268_12_gram7_checked : box12268_12_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram7_run box12268_12_gram7_left_eq box12268_12_gram7_right_eq box12268_12_gram8_checked box12268_12_gram9_checked

def box12268_12_gram5 : Tree 12 := .split 0 0x0 6 11 (-145146555485832) box12268_12_gram6 box12268_12_gram7
private theorem box12268_12_gram5_checked : box12268_12_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_12_gram5_run box12268_12_gram5_left_eq box12268_12_gram5_right_eq box12268_12_gram6_checked box12268_12_gram7_checked

def box12268_12_gram3 : Tree 12 := .split 16 0x92b686b282b5b28582b5b285617363b782b5b685b28564ba64b965b782b6b386 6 8 (-60880377984985) box12268_12_gram4 box12268_12_gram5
theorem box12268_12_gram3_checked : box12268_12_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_12_gram3_run box12268_12_gram3_left_eq box12268_12_gram3_right_eq box12268_12_gram4_checked box12268_12_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
