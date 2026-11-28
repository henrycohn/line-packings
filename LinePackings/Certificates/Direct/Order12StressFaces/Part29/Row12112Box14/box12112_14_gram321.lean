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
private theorem box12112_14_gram321_run : box12112_14_gram315_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram315_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram315_right

private def box12112_14_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram315_right 0 0 3 6 (-8825760515265) false).map Grid.toRows)
private def box12112_14_gram321_left : Option (Grid 12) := box12112_14_gram321_leftRows.map Grid.ofRows
private theorem box12112_14_gram321_left_eq : splitChild? row12112Orientation.signs box12112_14_gram315_right 0 0 3 6 (-8825760515265) false = box12112_14_gram321_left := by decide +kernel

private def box12112_14_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram315_right 0 0 3 6 (-8825760515265) true).map Grid.toRows)
private def box12112_14_gram321_right : Option (Grid 12) := box12112_14_gram321_rightRows.map Grid.ofRows
private theorem box12112_14_gram321_right_eq : splitChild? row12112Orientation.signs box12112_14_gram315_right 0 0 3 6 (-8825760515265) true = box12112_14_gram321_right := by decide +kernel

private def box12112_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram321_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_14_gram322_run0 : Option (Grid 12) := box12112_14_gram322_run0Rows.map Grid.ofRows
private theorem box12112_14_gram322_run0_eq : (box12112_14_gram321_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_14_gram322_run0 := by decide +kernel

private theorem box12112_14_gram322_run : box12112_14_gram321_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_14_gram322_run0 :=
  box12112_14_gram322_run0_eq

private def box12112_14_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram322_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram322_left : Option (Grid 12) := box12112_14_gram322_leftRows.map Grid.ofRows
private theorem box12112_14_gram322_left_eq : splitChild? row12112Orientation.signs box12112_14_gram322_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram322_left := by decide +kernel

private def box12112_14_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram322_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram322_right : Option (Grid 12) := box12112_14_gram322_rightRows.map Grid.ofRows
private theorem box12112_14_gram322_right_eq : splitChild? row12112Orientation.signs box12112_14_gram322_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram322_right := by decide +kernel

private theorem box12112_14_gram323_run : box12112_14_gram322_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram322_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram322_left

private def box12112_14_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram322_left 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram323_left : Option (Grid 12) := box12112_14_gram323_leftRows.map Grid.ofRows
private theorem box12112_14_gram323_left_eq : splitChild? row12112Orientation.signs box12112_14_gram322_left 0 0 2 3 (70008932717713) false = box12112_14_gram323_left := by decide +kernel

private def box12112_14_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram322_left 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram323_right : Option (Grid 12) := box12112_14_gram323_rightRows.map Grid.ofRows
private theorem box12112_14_gram323_right_eq : splitChild? row12112Orientation.signs box12112_14_gram322_left 0 0 2 3 (70008932717713) true = box12112_14_gram323_right := by decide +kernel

private def box12112_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram323_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130))).map Grid.toRows)
private def box12112_14_gram324_run0 : Option (Grid 12) := box12112_14_gram324_run0Rows.map Grid.ofRows
private theorem box12112_14_gram324_run0_eq : (box12112_14_gram323_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130)) = box12112_14_gram324_run0 := by decide +kernel

private theorem box12112_14_gram324_run : box12112_14_gram323_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130) = box12112_14_gram324_run0 :=
  box12112_14_gram324_run0_eq

private def box12112_14_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram324_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram324_left : Option (Grid 12) := box12112_14_gram324_leftRows.map Grid.ofRows
private theorem box12112_14_gram324_left_eq : splitChild? row12112Orientation.signs box12112_14_gram324_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram324_left := by decide +kernel

private def box12112_14_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram324_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram324_right : Option (Grid 12) := box12112_14_gram324_rightRows.map Grid.ofRows
private theorem box12112_14_gram324_right_eq : splitChild? row12112Orientation.signs box12112_14_gram324_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram324_right := by decide +kernel

private def box12112_14_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram324_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26365326132))).map Grid.toRows)
private def box12112_14_gram325_run0 : Option (Grid 12) := box12112_14_gram325_run0Rows.map Grid.ofRows
private theorem box12112_14_gram325_run0_eq : (box12112_14_gram324_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26365326132)) = box12112_14_gram325_run0 := by decide +kernel

private theorem box12112_14_gram325_run : box12112_14_gram324_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b26365326132) = box12112_14_gram325_run0 :=
  box12112_14_gram325_run0_eq

private def box12112_14_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram325_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram325_left : Option (Grid 12) := box12112_14_gram325_leftRows.map Grid.ofRows
private theorem box12112_14_gram325_left_eq : splitChild? row12112Orientation.signs box12112_14_gram325_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram325_left := by decide +kernel

private def box12112_14_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram325_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram325_right : Option (Grid 12) := box12112_14_gram325_rightRows.map Grid.ofRows
private theorem box12112_14_gram325_right_eq : splitChild? row12112Orientation.signs box12112_14_gram325_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram325_right := by decide +kernel

private def box12112_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram325_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_14_gram326_run0 : Option (Grid 12) := box12112_14_gram326_run0Rows.map Grid.ofRows
private theorem box12112_14_gram326_run0_eq : (box12112_14_gram325_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b563b2636582538291825182b37286328132)) = box12112_14_gram326_run0 := by decide +kernel

private theorem box12112_14_gram326_run : box12112_14_gram325_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b563b2636582538291825182b37286328132) = box12112_14_gram326_run0 :=
  box12112_14_gram326_run0_eq

def box12112_14_gram326 : Tree 12 := .close 24 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b563b2636582538291825182b37286328132
private theorem box12112_14_gram326_checked : box12112_14_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram326_run (by decide +kernel)

private def box12112_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram325_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_14_gram327_run0 : Option (Grid 12) := box12112_14_gram327_run0Rows.map Grid.ofRows
private theorem box12112_14_gram327_run0_eq : (box12112_14_gram325_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_14_gram327_run0 := by decide +kernel

private theorem box12112_14_gram327_run : box12112_14_gram325_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_14_gram327_run0 :=
  box12112_14_gram327_run0_eq

def box12112_14_gram327 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_14_gram327_checked : box12112_14_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram325_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram327_run (by decide +kernel)

def box12112_14_gram325 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b372b26365326132 2 8 (-102264373771162) box12112_14_gram326 box12112_14_gram327
private theorem box12112_14_gram325_checked : box12112_14_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram325_run box12112_14_gram325_left_eq box12112_14_gram325_right_eq box12112_14_gram326_checked box12112_14_gram327_checked

private def box12112_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram324_right.bind (run row12112Orientation.signs 16 0x8673b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3728632))).map Grid.toRows)
private def box12112_14_gram328_run0 : Option (Grid 12) := box12112_14_gram328_run0Rows.map Grid.ofRows
private theorem box12112_14_gram328_run0_eq : (box12112_14_gram324_right.bind (run row12112Orientation.signs 16 0x8673b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3728632)) = box12112_14_gram328_run0 := by decide +kernel

private theorem box12112_14_gram328_run : box12112_14_gram324_right.bind (run row12112Orientation.signs 16 0x8673b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3728632) = box12112_14_gram328_run0 :=
  box12112_14_gram328_run0_eq

private def box12112_14_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram328_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram328_left : Option (Grid 12) := box12112_14_gram328_leftRows.map Grid.ofRows
private theorem box12112_14_gram328_left_eq : splitChild? row12112Orientation.signs box12112_14_gram328_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram328_left := by decide +kernel

private def box12112_14_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram328_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram328_right : Option (Grid 12) := box12112_14_gram328_rightRows.map Grid.ofRows
private theorem box12112_14_gram328_right_eq : splitChild? row12112Orientation.signs box12112_14_gram328_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram328_right := by decide +kernel

private def box12112_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram328_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563b2636582538291825182b37281327132))).map Grid.toRows)
private def box12112_14_gram329_run0 : Option (Grid 12) := box12112_14_gram329_run0Rows.map Grid.ofRows
private theorem box12112_14_gram329_run0_eq : (box12112_14_gram328_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563b2636582538291825182b37281327132)) = box12112_14_gram329_run0 := by decide +kernel

private theorem box12112_14_gram329_run : box12112_14_gram328_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947283b563b2636582538291825182b37281327132) = box12112_14_gram329_run0 :=
  box12112_14_gram329_run0_eq

def box12112_14_gram329 : Tree 12 := .close 13 0x21b7b1a5a1947283b563b2636582538291825182b37281327132
private theorem box12112_14_gram329_checked : box12112_14_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram329_run (by decide +kernel)

private def box12112_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram328_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132))).map Grid.toRows)
private def box12112_14_gram330_run0 : Option (Grid 12) := box12112_14_gram330_run0Rows.map Grid.ofRows
private theorem box12112_14_gram330_run0_eq : (box12112_14_gram328_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132)) = box12112_14_gram330_run0 := by decide +kernel

private theorem box12112_14_gram330_run : box12112_14_gram328_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b5636582538291825182863281327132) = box12112_14_gram330_run0 :=
  box12112_14_gram330_run0_eq

def box12112_14_gram330 : Tree 12 := .close 12 0x21b7b1a5a1947283b5636582538291825182863281327132
private theorem box12112_14_gram330_checked : box12112_14_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram330_run (by decide +kernel)

def box12112_14_gram328 : Tree 12 := .split 16 0x8673b2637263b37276b3b2637263b37276b3b263b372b263b372b263b3728632 2 8 (-102264373771162) box12112_14_gram329 box12112_14_gram330
private theorem box12112_14_gram328_checked : box12112_14_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram328_run box12112_14_gram328_left_eq box12112_14_gram328_right_eq box12112_14_gram329_checked box12112_14_gram330_checked

def box12112_14_gram324 : Tree 12 := .split 11 0xb276b165768386327283865281526532613251322130 3 6 (-20791561235030) box12112_14_gram325 box12112_14_gram328
private theorem box12112_14_gram324_checked : box12112_14_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram324_run box12112_14_gram324_left_eq box12112_14_gram324_right_eq box12112_14_gram325_checked box12112_14_gram328_checked

private def box12112_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram323_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_14_gram331_run0 : Option (Grid 12) := box12112_14_gram331_run0Rows.map Grid.ofRows
private theorem box12112_14_gram331_run0_eq : (box12112_14_gram323_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_14_gram331_run0 := by decide +kernel

private theorem box12112_14_gram331_run : box12112_14_gram323_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_14_gram331_run0 :=
  box12112_14_gram331_run0_eq

private def box12112_14_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram331_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram331_left : Option (Grid 12) := box12112_14_gram331_leftRows.map Grid.ofRows
private theorem box12112_14_gram331_left_eq : splitChild? row12112Orientation.signs box12112_14_gram331_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram331_left := by decide +kernel

private def box12112_14_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram331_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram331_right : Option (Grid 12) := box12112_14_gram331_rightRows.map Grid.ofRows
private theorem box12112_14_gram331_right_eq : splitChild? row12112Orientation.signs box12112_14_gram331_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram331_right := by decide +kernel

private def box12112_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram331_left.bind (run row12112Orientation.signs 4 0x7263936261326032))).map Grid.toRows)
private def box12112_14_gram332_run0 : Option (Grid 12) := box12112_14_gram332_run0Rows.map Grid.ofRows
private theorem box12112_14_gram332_run0_eq : (box12112_14_gram331_left.bind (run row12112Orientation.signs 4 0x7263936261326032)) = box12112_14_gram332_run0 := by decide +kernel

private theorem box12112_14_gram332_run : box12112_14_gram331_left.bind (run row12112Orientation.signs 4 0x7263936261326032) = box12112_14_gram332_run0 :=
  box12112_14_gram332_run0_eq

private def box12112_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram332_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram332_left : Option (Grid 12) := box12112_14_gram332_leftRows.map Grid.ofRows
private theorem box12112_14_gram332_left_eq : splitChild? row12112Orientation.signs box12112_14_gram332_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram332_left := by decide +kernel

private def box12112_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram332_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram332_right : Option (Grid 12) := box12112_14_gram332_rightRows.map Grid.ofRows
private theorem box12112_14_gram332_right_eq : splitChild? row12112Orientation.signs box12112_14_gram332_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram332_right := by decide +kernel

private def box12112_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram332_left.bind (run row12112Orientation.signs 13 0x8296863292718296928686737632713292717283918386328132))).map Grid.toRows)
private def box12112_14_gram333_run0 : Option (Grid 12) := box12112_14_gram333_run0Rows.map Grid.ofRows
private theorem box12112_14_gram333_run0_eq : (box12112_14_gram332_left.bind (run row12112Orientation.signs 13 0x8296863292718296928686737632713292717283918386328132)) = box12112_14_gram333_run0 := by decide +kernel

private theorem box12112_14_gram333_run : box12112_14_gram332_left.bind (run row12112Orientation.signs 13 0x8296863292718296928686737632713292717283918386328132) = box12112_14_gram333_run0 :=
  box12112_14_gram333_run0_eq

def box12112_14_gram333 : Tree 12 := .close 13 0x8296863292718296928686737632713292717283918386328132
private theorem box12112_14_gram333_checked : box12112_14_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram333_run (by decide +kernel)

private def box12112_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram332_right.bind (run row12112Orientation.signs 22 0x6194648384914391869091829082905292719071928695828632713270329031728391825082865281328032))).map Grid.toRows)
private def box12112_14_gram334_run0 : Option (Grid 12) := box12112_14_gram334_run0Rows.map Grid.ofRows
private theorem box12112_14_gram334_run0_eq : (box12112_14_gram332_right.bind (run row12112Orientation.signs 22 0x6194648384914391869091829082905292719071928695828632713270329031728391825082865281328032)) = box12112_14_gram334_run0 := by decide +kernel

private theorem box12112_14_gram334_run : box12112_14_gram332_right.bind (run row12112Orientation.signs 22 0x6194648384914391869091829082905292719071928695828632713270329031728391825082865281328032) = box12112_14_gram334_run0 :=
  box12112_14_gram334_run0_eq

def box12112_14_gram334 : Tree 12 := .close 22 0x6194648384914391869091829082905292719071928695828632713270329031728391825082865281328032
private theorem box12112_14_gram334_checked : box12112_14_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram334_run (by decide +kernel)

def box12112_14_gram332 : Tree 12 := .split 4 0x7263936261326032 2 8 (-102264373771162) box12112_14_gram333 box12112_14_gram334
private theorem box12112_14_gram332_checked : box12112_14_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram332_run box12112_14_gram332_left_eq box12112_14_gram332_right_eq box12112_14_gram333_checked box12112_14_gram334_checked

private def box12112_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram331_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032))).map Grid.toRows)
private def box12112_14_gram335_run0 : Option (Grid 12) := box12112_14_gram335_run0Rows.map Grid.ofRows
private theorem box12112_14_gram335_run0_eq : (box12112_14_gram331_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032)) = box12112_14_gram335_run0 := by decide +kernel

private theorem box12112_14_gram335_run : box12112_14_gram331_right.bind (run row12112Orientation.signs 6 0x902190639362653261326032) = box12112_14_gram335_run0 :=
  box12112_14_gram335_run0_eq

private def box12112_14_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram335_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram335_left : Option (Grid 12) := box12112_14_gram335_leftRows.map Grid.ofRows
private theorem box12112_14_gram335_left_eq : splitChild? row12112Orientation.signs box12112_14_gram335_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram335_left := by decide +kernel

private def box12112_14_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram335_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram335_right : Option (Grid 12) := box12112_14_gram335_rightRows.map Grid.ofRows
private theorem box12112_14_gram335_right_eq : splitChild? row12112Orientation.signs box12112_14_gram335_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram335_right := by decide +kernel

private def box12112_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram335_left.bind (run row12112Orientation.signs 32 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b376768390528132907186909286b165906591837183816380639582658293629052869092868063869095829562927190717063865265327683728391835382508286328132))).map Grid.toRows)
private def box12112_14_gram336_run0 : Option (Grid 12) := box12112_14_gram336_run0Rows.map Grid.ofRows
private theorem box12112_14_gram336_run0_eq : (box12112_14_gram335_left.bind (run row12112Orientation.signs 32 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b376768390528132907186909286b165906591837183816380639582658293629052869092868063869095829562927190717063865265327683728391835382508286328132)) = box12112_14_gram336_run0 := by decide +kernel

private def box12112_14_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram336_run0.bind (run row12112Orientation.signs 18 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b37676839052))).map Grid.toRows)
private def box12112_14_gram336_run32 : Option (Grid 12) := box12112_14_gram336_run32Rows.map Grid.ofRows
private theorem box12112_14_gram336_run32_eq : (box12112_14_gram336_run0.bind (run row12112Orientation.signs 18 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b37676839052)) = box12112_14_gram336_run32 := by decide +kernel

private theorem box12112_14_gram336_run : box12112_14_gram335_left.bind (run row12112Orientation.signs 50 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b376768390528132907186909286b165906591837183816380639582658293629052869092868063869095829562927190717063865265327683728391835382508286328132) = box12112_14_gram336_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b376768390528132907186909286b165906591837183816380639582658293629052869092868063869095829562927190717063865265327683728391835382508286328132 box12112_14_gram336_run0_eq (box12112_14_gram336_run32_eq)

def box12112_14_gram336 : Tree 12 := .close 50 0x71b6b176b1a5a19476837183b563816351636582b1328690619853869086b376768390528132907186909286b165906591837183816380639582658293629052869092868063869095829562927190717063865265327683728391835382508286328132
private theorem box12112_14_gram336_checked : box12112_14_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram336_run (by decide +kernel)

private def box12112_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram335_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563a182b172b321b387a8b5b1a5b873b563b263b372a251b821b321b1a5b563b263b372b172b263b372a194b2639182b3729286b2767683658286327132b16572835382518286528132))).map Grid.toRows)
private def box12112_14_gram337_run0 : Option (Grid 12) := box12112_14_gram337_run0Rows.map Grid.ofRows
private theorem box12112_14_gram337_run0_eq : (box12112_14_gram335_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5b563a182b172b321b387a8b5b1a5b873b563b263b372a251b821b321b1a5b563b263b372b172b263b372a194b2639182b3729286b2767683658286327132b16572835382518286528132)) = box12112_14_gram337_run0 := by decide +kernel

private def box12112_14_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram337_run0.bind (run row12112Orientation.signs 10 0x81528132825151bab1a5b563a182b172b321b387))).map Grid.toRows)
private def box12112_14_gram337_run32 : Option (Grid 12) := box12112_14_gram337_run32Rows.map Grid.ofRows
private theorem box12112_14_gram337_run32_eq : (box12112_14_gram337_run0.bind (run row12112Orientation.signs 10 0x81528132825151bab1a5b563a182b172b321b387)) = box12112_14_gram337_run32 := by decide +kernel

private theorem box12112_14_gram337_run : box12112_14_gram335_right.bind (run row12112Orientation.signs 42 0x81528132825151bab1a5b563a182b172b321b387a8b5b1a5b873b563b263b372a251b821b321b1a5b563b263b372b172b263b372a194b2639182b3729286b2767683658286327132b16572835382518286528132) = box12112_14_gram337_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x81528132825151bab1a5b563a182b172b321b387a8b5b1a5b873b563b263b372a251b821b321b1a5b563b263b372b172b263b372a194b2639182b3729286b2767683658286327132b16572835382518286528132 box12112_14_gram337_run0_eq (box12112_14_gram337_run32_eq)

def box12112_14_gram337 : Tree 12 := .close 42 0x81528132825151bab1a5b563a182b172b321b387a8b5b1a5b873b563b263b372a251b821b321b1a5b563b263b372b172b263b372a194b2639182b3729286b2767683658286327132b16572835382518286528132
private theorem box12112_14_gram337_checked : box12112_14_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram337_run (by decide +kernel)

def box12112_14_gram335 : Tree 12 := .split 6 0x902190639362653261326032 2 8 (-102264373771162) box12112_14_gram336 box12112_14_gram337
private theorem box12112_14_gram335_checked : box12112_14_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram335_run box12112_14_gram335_left_eq box12112_14_gram335_right_eq box12112_14_gram336_checked box12112_14_gram337_checked

def box12112_14_gram331 : Tree 12 := .split 4 0x9271728351322130 3 6 (-20791561235030) box12112_14_gram332 box12112_14_gram335
private theorem box12112_14_gram331_checked : box12112_14_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram331_run box12112_14_gram331_left_eq box12112_14_gram331_right_eq box12112_14_gram332_checked box12112_14_gram335_checked

def box12112_14_gram323 : Tree 12 := .split 0 0x0 2 3 (70008932717713) box12112_14_gram324 box12112_14_gram331
private theorem box12112_14_gram323_checked : box12112_14_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram323_run box12112_14_gram323_left_eq box12112_14_gram323_right_eq box12112_14_gram324_checked box12112_14_gram331_checked

private def box12112_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram322_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_14_gram338_run0 : Option (Grid 12) := box12112_14_gram338_run0Rows.map Grid.ofRows
private theorem box12112_14_gram338_run0_eq : (box12112_14_gram322_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_14_gram338_run0 := by decide +kernel

private theorem box12112_14_gram338_run : box12112_14_gram322_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_14_gram338_run0 :=
  box12112_14_gram338_run0_eq

private def box12112_14_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram338_run0 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram338_left : Option (Grid 12) := box12112_14_gram338_leftRows.map Grid.ofRows
private theorem box12112_14_gram338_left_eq : splitChild? row12112Orientation.signs box12112_14_gram338_run0 0 0 2 3 (70008932717713) false = box12112_14_gram338_left := by decide +kernel

private def box12112_14_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram338_run0 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram338_right : Option (Grid 12) := box12112_14_gram338_rightRows.map Grid.ofRows
private theorem box12112_14_gram338_right_eq : splitChild? row12112Orientation.signs box12112_14_gram338_run0 0 0 2 3 (70008932717713) true = box12112_14_gram338_right := by decide +kernel

private def box12112_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram338_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_14_gram339_run0 : Option (Grid 12) := box12112_14_gram339_run0Rows.map Grid.ofRows
private theorem box12112_14_gram339_run0_eq : (box12112_14_gram338_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_14_gram339_run0 := by decide +kernel

private theorem box12112_14_gram339_run : box12112_14_gram338_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_14_gram339_run0 :=
  box12112_14_gram339_run0_eq

def box12112_14_gram339 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_14_gram339_checked : box12112_14_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram339_run (by decide +kernel)

private def box12112_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram338_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130))).map Grid.toRows)
private def box12112_14_gram340_run0 : Option (Grid 12) := box12112_14_gram340_run0Rows.map Grid.ofRows
private theorem box12112_14_gram340_run0_eq : (box12112_14_gram338_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130)) = box12112_14_gram340_run0 := by decide +kernel

private theorem box12112_14_gram340_run : box12112_14_gram338_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130) = box12112_14_gram340_run0 :=
  box12112_14_gram340_run0_eq

private def box12112_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram340_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram340_left : Option (Grid 12) := box12112_14_gram340_leftRows.map Grid.ofRows
private theorem box12112_14_gram340_left_eq : splitChild? row12112Orientation.signs box12112_14_gram340_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram340_left := by decide +kernel

private def box12112_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram340_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram340_right : Option (Grid 12) := box12112_14_gram340_rightRows.map Grid.ofRows
private theorem box12112_14_gram340_right_eq : splitChild? row12112Orientation.signs box12112_14_gram340_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram340_right := by decide +kernel

private def box12112_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram340_left.bind (run row12112Orientation.signs 32 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b86372639182906271329271b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37261326032))).map Grid.toRows)
private def box12112_14_gram341_run0 : Option (Grid 12) := box12112_14_gram341_run0Rows.map Grid.ofRows
private theorem box12112_14_gram341_run0_eq : (box12112_14_gram340_left.bind (run row12112Orientation.signs 32 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b86372639182906271329271b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37261326032)) = box12112_14_gram341_run0 := by decide +kernel

private def box12112_14_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram341_run0.bind (run row12112Orientation.signs 32 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b8637263918290627132))).map Grid.toRows)
private def box12112_14_gram341_run32 : Option (Grid 12) := box12112_14_gram341_run32Rows.map Grid.ofRows
private theorem box12112_14_gram341_run32_eq : (box12112_14_gram341_run0.bind (run row12112Orientation.signs 32 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b8637263918290627132)) = box12112_14_gram341_run32 := by decide +kernel

private def box12112_14_gram341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram341_run32.bind (run row12112Orientation.signs 6 0x619480639082849190718690))).map Grid.toRows)
private def box12112_14_gram341_run64 : Option (Grid 12) := box12112_14_gram341_run64Rows.map Grid.ofRows
private theorem box12112_14_gram341_run64_eq : (box12112_14_gram341_run32.bind (run row12112Orientation.signs 6 0x619480639082849190718690)) = box12112_14_gram341_run64 := by decide +kernel

private theorem box12112_14_gram341_run : box12112_14_gram340_left.bind (run row12112Orientation.signs 70 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b86372639182906271329271b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37261326032) = box12112_14_gram341_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b86372639182906271329271b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37261326032 box12112_14_gram341_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b8637263918290627132 box12112_14_gram341_run32_eq (box12112_14_gram341_run64_eq))

private def box12112_14_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram341_run64 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram341_left : Option (Grid 12) := box12112_14_gram341_leftRows.map Grid.ofRows
private theorem box12112_14_gram341_left_eq : splitChild? row12112Orientation.signs box12112_14_gram341_run64 0 0 2 8 (-79087867400196) false = box12112_14_gram341_left := by decide +kernel

private def box12112_14_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram341_run64 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram341_right : Option (Grid 12) := box12112_14_gram341_rightRows.map Grid.ofRows
private theorem box12112_14_gram341_right_eq : splitChild? row12112Orientation.signs box12112_14_gram341_run64 0 0 2 8 (-79087867400196) true = box12112_14_gram341_right := by decide +kernel

private def box12112_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram341_left.bind (run row12112Orientation.signs 6 0x918491828132846186906480))).map Grid.toRows)
private def box12112_14_gram342_run0 : Option (Grid 12) := box12112_14_gram342_run0Rows.map Grid.ofRows
private theorem box12112_14_gram342_run0_eq : (box12112_14_gram341_left.bind (run row12112Orientation.signs 6 0x918491828132846186906480)) = box12112_14_gram342_run0 := by decide +kernel

private theorem box12112_14_gram342_run : box12112_14_gram341_left.bind (run row12112Orientation.signs 6 0x918491828132846186906480) = box12112_14_gram342_run0 :=
  box12112_14_gram342_run0_eq

def box12112_14_gram342 : Tree 12 := .close 6 0x918491828132846186906480
private theorem box12112_14_gram342_checked : box12112_14_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram342_run (by decide +kernel)

private def box12112_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram341_right.bind (run row12112Orientation.signs 6 0x918491828132846186906480))).map Grid.toRows)
private def box12112_14_gram343_run0 : Option (Grid 12) := box12112_14_gram343_run0Rows.map Grid.ofRows
private theorem box12112_14_gram343_run0_eq : (box12112_14_gram341_right.bind (run row12112Orientation.signs 6 0x918491828132846186906480)) = box12112_14_gram343_run0 := by decide +kernel

private theorem box12112_14_gram343_run : box12112_14_gram341_right.bind (run row12112Orientation.signs 6 0x918491828132846186906480) = box12112_14_gram343_run0 :=
  box12112_14_gram343_run0_eq

def box12112_14_gram343 : Tree 12 := .close 6 0x918491828132846186906480
private theorem box12112_14_gram343_checked : box12112_14_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram343_run (by decide +kernel)

def box12112_14_gram341 : Tree 12 := .split 70 0x61948063908284919071869064809286867380637063918290827132849192719071928676b3867390737263806370639182936271329271b387928676b3b8738673b86372639182906271329271b387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37261326032 2 8 (-79087867400196) box12112_14_gram342 box12112_14_gram343
private theorem box12112_14_gram341_checked : box12112_14_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram340_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram341_run box12112_14_gram341_left_eq box12112_14_gram341_right_eq box12112_14_gram342_checked box12112_14_gram343_checked

private def box12112_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram340_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b263b38776b3b873b863b387b873b863b387b873b86386326532))).map Grid.toRows)
private def box12112_14_gram344_run0 : Option (Grid 12) := box12112_14_gram344_run0Rows.map Grid.ofRows
private theorem box12112_14_gram344_run0_eq : (box12112_14_gram340_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b263b38776b3b873b863b387b873b863b387b873b86386326532)) = box12112_14_gram344_run0 := by decide +kernel

private theorem box12112_14_gram344_run : box12112_14_gram340_right.bind (run row12112Orientation.signs 30 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b263b38776b3b873b863b387b873b863b387b873b86386326532) = box12112_14_gram344_run0 :=
  box12112_14_gram344_run0_eq

def box12112_14_gram344 : Tree 12 := .close 30 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b263b38776b3b873b863b387b873b863b387b873b86386326532
private theorem box12112_14_gram344_checked : box12112_14_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram344_run (by decide +kernel)

def box12112_14_gram340 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b16576837283b2635382518286328132613251322130 3 6 (-20791561235030) box12112_14_gram341 box12112_14_gram344
private theorem box12112_14_gram340_checked : box12112_14_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram340_run box12112_14_gram340_left_eq box12112_14_gram340_right_eq box12112_14_gram341_checked box12112_14_gram344_checked

def box12112_14_gram338 : Tree 12 := .split 1 0x8652 2 3 (70008932717713) box12112_14_gram339 box12112_14_gram340
private theorem box12112_14_gram338_checked : box12112_14_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram338_run box12112_14_gram338_left_eq box12112_14_gram338_right_eq box12112_14_gram339_checked box12112_14_gram340_checked

def box12112_14_gram322 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-90676120585679) box12112_14_gram323 box12112_14_gram338
private theorem box12112_14_gram322_checked : box12112_14_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram322_run box12112_14_gram322_left_eq box12112_14_gram322_right_eq box12112_14_gram323_checked box12112_14_gram338_checked

private def box12112_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram321_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_14_gram345_run0 : Option (Grid 12) := box12112_14_gram345_run0Rows.map Grid.ofRows
private theorem box12112_14_gram345_run0_eq : (box12112_14_gram321_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_14_gram345_run0 := by decide +kernel

private theorem box12112_14_gram345_run : box12112_14_gram321_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_14_gram345_run0 :=
  box12112_14_gram345_run0_eq

private def box12112_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram345_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram345_left : Option (Grid 12) := box12112_14_gram345_leftRows.map Grid.ofRows
private theorem box12112_14_gram345_left_eq : splitChild? row12112Orientation.signs box12112_14_gram345_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram345_left := by decide +kernel

private def box12112_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram345_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram345_right : Option (Grid 12) := box12112_14_gram345_rightRows.map Grid.ofRows
private theorem box12112_14_gram345_right_eq : splitChild? row12112Orientation.signs box12112_14_gram345_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram345_right := by decide +kernel

private theorem box12112_14_gram346_run : box12112_14_gram345_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram345_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram345_left

private def box12112_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram345_left 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram346_left : Option (Grid 12) := box12112_14_gram346_leftRows.map Grid.ofRows
private theorem box12112_14_gram346_left_eq : splitChild? row12112Orientation.signs box12112_14_gram345_left 0 0 2 3 (70008932717713) false = box12112_14_gram346_left := by decide +kernel

private def box12112_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram345_left 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram346_right : Option (Grid 12) := box12112_14_gram346_rightRows.map Grid.ofRows
private theorem box12112_14_gram346_right_eq : splitChild? row12112Orientation.signs box12112_14_gram345_left 0 0 2 3 (70008932717713) true = box12112_14_gram346_right := by decide +kernel

private def box12112_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram346_left.bind (run row12112Orientation.signs 32 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b2767683728372638632b16576838652653261322130))).map Grid.toRows)
private def box12112_14_gram347_run0 : Option (Grid 12) := box12112_14_gram347_run0Rows.map Grid.ofRows
private theorem box12112_14_gram347_run0_eq : (box12112_14_gram346_left.bind (run row12112Orientation.signs 32 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b2767683728372638632b16576838652653261322130)) = box12112_14_gram347_run0 := by decide +kernel

private def box12112_14_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram347_run0.bind (run row12112Orientation.signs 32 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b832))).map Grid.toRows)
private def box12112_14_gram347_run32 : Option (Grid 12) := box12112_14_gram347_run32Rows.map Grid.ofRows
private theorem box12112_14_gram347_run32_eq : (box12112_14_gram347_run0.bind (run row12112Orientation.signs 32 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b832)) = box12112_14_gram347_run32 := by decide +kernel

private def box12112_14_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram347_run32.bind (run row12112Orientation.signs 7 0x51bab387b1a591a4b87351bab1a5))).map Grid.toRows)
private def box12112_14_gram347_run64 : Option (Grid 12) := box12112_14_gram347_run64Rows.map Grid.ofRows
private theorem box12112_14_gram347_run64_eq : (box12112_14_gram347_run32.bind (run row12112Orientation.signs 7 0x51bab387b1a591a4b87351bab1a5)) = box12112_14_gram347_run64 := by decide +kernel

private theorem box12112_14_gram347_run : box12112_14_gram346_left.bind (run row12112Orientation.signs 71 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b2767683728372638632b16576838652653261322130) = box12112_14_gram347_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b2767683728372638632b16576838652653261322130 box12112_14_gram347_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b832 box12112_14_gram347_run32_eq (box12112_14_gram347_run64_eq))

private def box12112_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram347_run64 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram347_left : Option (Grid 12) := box12112_14_gram347_leftRows.map Grid.ofRows
private theorem box12112_14_gram347_left_eq : splitChild? row12112Orientation.signs box12112_14_gram347_run64 0 0 3 6 (3140040204500) false = box12112_14_gram347_left := by decide +kernel

private def box12112_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram347_run64 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram347_right : Option (Grid 12) := box12112_14_gram347_rightRows.map Grid.ofRows
private theorem box12112_14_gram347_right_eq : splitChild? row12112Orientation.signs box12112_14_gram347_run64 0 0 3 6 (3140040204500) true = box12112_14_gram347_right := by decide +kernel

private def box12112_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram347_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271))).map Grid.toRows)
private def box12112_14_gram348_run0 : Option (Grid 12) := box12112_14_gram348_run0Rows.map Grid.ofRows
private theorem box12112_14_gram348_run0_eq : (box12112_14_gram347_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271)) = box12112_14_gram348_run0 := by decide +kernel

private theorem box12112_14_gram348_run : box12112_14_gram347_left.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271) = box12112_14_gram348_run0 :=
  box12112_14_gram348_run0_eq

def box12112_14_gram348 : Tree 12 := .close 9 0xb1a5a1949183b563936281526532b1329271
private theorem box12112_14_gram348_checked : box12112_14_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram348_run (by decide +kernel)

private def box12112_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram347_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271))).map Grid.toRows)
private def box12112_14_gram349_run0 : Option (Grid 12) := box12112_14_gram349_run0Rows.map Grid.ofRows
private theorem box12112_14_gram349_run0_eq : (box12112_14_gram347_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271)) = box12112_14_gram349_run0 := by decide +kernel

private theorem box12112_14_gram349_run : box12112_14_gram347_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b563936281526532b1329271) = box12112_14_gram349_run0 :=
  box12112_14_gram349_run0_eq

def box12112_14_gram349 : Tree 12 := .close 9 0xb1a5a1949183b563936281526532b1329271
private theorem box12112_14_gram349_checked : box12112_14_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram349_run (by decide +kernel)

def box12112_14_gram347 : Tree 12 := .split 71 0x51bab387b1a591a4b87351bab1a5a152b832b1325132a25151baa2b8b3875386a8b5b873b563b263a152b8326532b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b263b8326532b3875386b873b263b8326532b3875386b873b263b832b387b873b263b372b832b263b372b263b372b2767683728372638632b16576838652653261322130 3 6 (3140040204500) box12112_14_gram348 box12112_14_gram349
private theorem box12112_14_gram347_checked : box12112_14_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram347_run box12112_14_gram347_left_eq box12112_14_gram347_right_eq box12112_14_gram348_checked box12112_14_gram349_checked

private def box12112_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram346_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130))).map Grid.toRows)
private def box12112_14_gram350_run0 : Option (Grid 12) := box12112_14_gram350_run0Rows.map Grid.ofRows
private theorem box12112_14_gram350_run0_eq : (box12112_14_gram346_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130)) = box12112_14_gram350_run0 := by decide +kernel

private theorem box12112_14_gram350_run : box12112_14_gram346_right.bind (run row12112Orientation.signs 6 0x927172838132513272302130) = box12112_14_gram350_run0 :=
  box12112_14_gram350_run0_eq

private def box12112_14_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram350_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram350_left : Option (Grid 12) := box12112_14_gram350_leftRows.map Grid.ofRows
private theorem box12112_14_gram350_left_eq : splitChild? row12112Orientation.signs box12112_14_gram350_run0 0 0 3 6 (3140040204500) false = box12112_14_gram350_left := by decide +kernel

private def box12112_14_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram350_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram350_right : Option (Grid 12) := box12112_14_gram350_rightRows.map Grid.ofRows
private theorem box12112_14_gram350_right_eq : splitChild? row12112Orientation.signs box12112_14_gram350_run0 0 0 3 6 (3140040204500) true = box12112_14_gram350_right := by decide +kernel

private def box12112_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram350_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032))).map Grid.toRows)
private def box12112_14_gram351_run0 : Option (Grid 12) := box12112_14_gram351_run0Rows.map Grid.ofRows
private theorem box12112_14_gram351_run0_eq : (box12112_14_gram350_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032)) = box12112_14_gram351_run0 := by decide +kernel

private theorem box12112_14_gram351_run : box12112_14_gram350_left.bind (run row12112Orientation.signs 6 0x726390639362906261326032) = box12112_14_gram351_run0 :=
  box12112_14_gram351_run0_eq

private def box12112_14_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram351_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram351_left : Option (Grid 12) := box12112_14_gram351_leftRows.map Grid.ofRows
private theorem box12112_14_gram351_left_eq : splitChild? row12112Orientation.signs box12112_14_gram351_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram351_left := by decide +kernel

private def box12112_14_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram351_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram351_right : Option (Grid 12) := box12112_14_gram351_rightRows.map Grid.ofRows
private theorem box12112_14_gram351_right_eq : splitChild? row12112Orientation.signs box12112_14_gram351_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram351_right := by decide +kernel

private def box12112_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram351_left.bind (run row12112Orientation.signs 32 0xb2638063b3728690b2638063b372b263b372b263b37290718173b263b372713270327283b2637263b3767683b162863286909071706386527683918386328132))).map Grid.toRows)
private def box12112_14_gram352_run0 : Option (Grid 12) := box12112_14_gram352_run0Rows.map Grid.ofRows
private theorem box12112_14_gram352_run0_eq : (box12112_14_gram351_left.bind (run row12112Orientation.signs 32 0xb2638063b3728690b2638063b372b263b372b263b37290718173b263b372713270327283b2637263b3767683b162863286909071706386527683918386328132)) = box12112_14_gram352_run0 := by decide +kernel

private theorem box12112_14_gram352_run : box12112_14_gram351_left.bind (run row12112Orientation.signs 32 0xb2638063b3728690b2638063b372b263b372b263b37290718173b263b372713270327283b2637263b3767683b162863286909071706386527683918386328132) = box12112_14_gram352_run0 :=
  box12112_14_gram352_run0_eq

private def box12112_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram352_run0 0 0 2 3 (78152654591868) false).map Grid.toRows)
private def box12112_14_gram352_left : Option (Grid 12) := box12112_14_gram352_leftRows.map Grid.ofRows
private theorem box12112_14_gram352_left_eq : splitChild? row12112Orientation.signs box12112_14_gram352_run0 0 0 2 3 (78152654591868) false = box12112_14_gram352_left := by decide +kernel

private def box12112_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram352_run0 0 0 2 3 (78152654591868) true).map Grid.toRows)
private def box12112_14_gram352_right : Option (Grid 12) := box12112_14_gram352_rightRows.map Grid.ofRows
private theorem box12112_14_gram352_right_eq : splitChild? row12112Orientation.signs box12112_14_gram352_run0 0 0 2 3 (78152654591868) true = box12112_14_gram352_right := by decide +kernel

private def box12112_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram352_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56365825182b372b172936286328132))).map Grid.toRows)
private def box12112_14_gram353_run0 : Option (Grid 12) := box12112_14_gram353_run0Rows.map Grid.ofRows
private theorem box12112_14_gram353_run0_eq : (box12112_14_gram352_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56365825182b372b172936286328132)) = box12112_14_gram353_run0 := by decide +kernel

private theorem box12112_14_gram353_run : box12112_14_gram352_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56365825182b372b172936286328132) = box12112_14_gram353_run0 :=
  box12112_14_gram353_run0_eq

def box12112_14_gram353 : Tree 12 := .close 11 0xb1a5a1949183b56365825182b372b172936286328132
private theorem box12112_14_gram353_checked : box12112_14_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram353_run (by decide +kernel)

private def box12112_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram352_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37265328132513286902130))).map Grid.toRows)
private def box12112_14_gram354_run0 : Option (Grid 12) := box12112_14_gram354_run0Rows.map Grid.ofRows
private theorem box12112_14_gram354_run0_eq : (box12112_14_gram352_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37265328132513286902130)) = box12112_14_gram354_run0 := by decide +kernel

private theorem box12112_14_gram354_run : box12112_14_gram352_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37265328132513286902130) = box12112_14_gram354_run0 :=
  box12112_14_gram354_run0_eq

def box12112_14_gram354 : Tree 12 := .close 17 0x21b7b1a5a194728391837183b563b263658253825182b37265328132513286902130
private theorem box12112_14_gram354_checked : box12112_14_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram354_run (by decide +kernel)

def box12112_14_gram352 : Tree 12 := .split 32 0xb2638063b3728690b2638063b372b263b372b263b37290718173b263b372713270327283b2637263b3767683b162863286909071706386527683918386328132 2 3 (78152654591868) box12112_14_gram353 box12112_14_gram354
private theorem box12112_14_gram352_checked : box12112_14_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram352_run box12112_14_gram352_left_eq box12112_14_gram352_right_eq box12112_14_gram353_checked box12112_14_gram354_checked

private def box12112_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram351_right.bind (run row12112Orientation.signs 25 0x72b1b27121b7b1a5b563b263b372b263b372b172b2767683b2636582863265327132b165a194728353829182518286528132))).map Grid.toRows)
private def box12112_14_gram355_run0 : Option (Grid 12) := box12112_14_gram355_run0Rows.map Grid.ofRows
private theorem box12112_14_gram355_run0_eq : (box12112_14_gram351_right.bind (run row12112Orientation.signs 25 0x72b1b27121b7b1a5b563b263b372b263b372b172b2767683b2636582863265327132b165a194728353829182518286528132)) = box12112_14_gram355_run0 := by decide +kernel

private theorem box12112_14_gram355_run : box12112_14_gram351_right.bind (run row12112Orientation.signs 25 0x72b1b27121b7b1a5b563b263b372b263b372b172b2767683b2636582863265327132b165a194728353829182518286528132) = box12112_14_gram355_run0 :=
  box12112_14_gram355_run0_eq

def box12112_14_gram355 : Tree 12 := .close 25 0x72b1b27121b7b1a5b563b263b372b263b372b172b2767683b2636582863265327132b165a194728353829182518286528132
private theorem box12112_14_gram355_checked : box12112_14_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram355_run (by decide +kernel)

def box12112_14_gram351 : Tree 12 := .split 6 0x726390639362906261326032 2 8 (-102264373771162) box12112_14_gram352 box12112_14_gram355
private theorem box12112_14_gram351_checked : box12112_14_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram351_run box12112_14_gram351_left_eq box12112_14_gram351_right_eq box12112_14_gram352_checked box12112_14_gram355_checked

private def box12112_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram350_right.bind (run row12112Orientation.signs 14 0x72638690907170639021768391839362b16290628652653261326032))).map Grid.toRows)
private def box12112_14_gram356_run0 : Option (Grid 12) := box12112_14_gram356_run0Rows.map Grid.ofRows
private theorem box12112_14_gram356_run0_eq : (box12112_14_gram350_right.bind (run row12112Orientation.signs 14 0x72638690907170639021768391839362b16290628652653261326032)) = box12112_14_gram356_run0 := by decide +kernel

private theorem box12112_14_gram356_run : box12112_14_gram350_right.bind (run row12112Orientation.signs 14 0x72638690907170639021768391839362b16290628652653261326032) = box12112_14_gram356_run0 :=
  box12112_14_gram356_run0_eq

private def box12112_14_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram356_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram356_left : Option (Grid 12) := box12112_14_gram356_leftRows.map Grid.ofRows
private theorem box12112_14_gram356_left_eq : splitChild? row12112Orientation.signs box12112_14_gram356_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram356_left := by decide +kernel

private def box12112_14_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram356_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram356_right : Option (Grid 12) := box12112_14_gram356_rightRows.map Grid.ofRows
private theorem box12112_14_gram356_right_eq : splitChild? row12112Orientation.signs box12112_14_gram356_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram356_right := by decide +kernel

private def box12112_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram356_left.bind (run row12112Orientation.signs 14 0xb263b3727283b2637263b37676838163863286909071706376838632))).map Grid.toRows)
private def box12112_14_gram357_run0 : Option (Grid 12) := box12112_14_gram357_run0Rows.map Grid.ofRows
private theorem box12112_14_gram357_run0_eq : (box12112_14_gram356_left.bind (run row12112Orientation.signs 14 0xb263b3727283b2637263b37676838163863286909071706376838632)) = box12112_14_gram357_run0 := by decide +kernel

private theorem box12112_14_gram357_run : box12112_14_gram356_left.bind (run row12112Orientation.signs 14 0xb263b3727283b2637263b37676838163863286909071706376838632) = box12112_14_gram357_run0 :=
  box12112_14_gram357_run0_eq

private def box12112_14_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram357_run0 0 0 2 3 (78152654591868) false).map Grid.toRows)
private def box12112_14_gram357_left : Option (Grid 12) := box12112_14_gram357_leftRows.map Grid.ofRows
private theorem box12112_14_gram357_left_eq : splitChild? row12112Orientation.signs box12112_14_gram357_run0 0 0 2 3 (78152654591868) false = box12112_14_gram357_left := by decide +kernel

private def box12112_14_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram357_run0 0 0 2 3 (78152654591868) true).map Grid.toRows)
private def box12112_14_gram357_right : Option (Grid 12) := box12112_14_gram357_rightRows.map Grid.ofRows
private theorem box12112_14_gram357_right_eq : splitChild? row12112Orientation.signs box12112_14_gram357_run0 0 0 2 3 (78152654591868) true = box12112_14_gram357_right := by decide +kernel

private def box12112_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram357_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56365825182b372b1729362863281327132))).map Grid.toRows)
private def box12112_14_gram358_run0 : Option (Grid 12) := box12112_14_gram358_run0Rows.map Grid.ofRows
private theorem box12112_14_gram358_run0_eq : (box12112_14_gram357_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56365825182b372b1729362863281327132)) = box12112_14_gram358_run0 := by decide +kernel

private theorem box12112_14_gram358_run : box12112_14_gram357_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56365825182b372b1729362863281327132) = box12112_14_gram358_run0 :=
  box12112_14_gram358_run0_eq

def box12112_14_gram358 : Tree 12 := .close 12 0xb1a5a1949183b56365825182b372b1729362863281327132
private theorem box12112_14_gram358_checked : box12112_14_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram358_run (by decide +kernel)

private def box12112_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram357_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3726532813251322130))).map Grid.toRows)
private def box12112_14_gram359_run0 : Option (Grid 12) := box12112_14_gram359_run0Rows.map Grid.ofRows
private theorem box12112_14_gram359_run0_eq : (box12112_14_gram357_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3726532813251322130)) = box12112_14_gram359_run0 := by decide +kernel

private theorem box12112_14_gram359_run : box12112_14_gram357_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3726532813251322130) = box12112_14_gram359_run0 :=
  box12112_14_gram359_run0_eq

def box12112_14_gram359 : Tree 12 := .close 15 0x21b7b1a5a194728391837183b563b26365825182b3726532813251322130
private theorem box12112_14_gram359_checked : box12112_14_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram359_run (by decide +kernel)

def box12112_14_gram357 : Tree 12 := .split 14 0xb263b3727283b2637263b37676838163863286909071706376838632 2 3 (78152654591868) box12112_14_gram358 box12112_14_gram359
private theorem box12112_14_gram357_checked : box12112_14_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram357_run box12112_14_gram357_left_eq box12112_14_gram357_right_eq box12112_14_gram358_checked box12112_14_gram359_checked

private def box12112_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram356_right.bind (run row12112Orientation.signs 23 0xb28686b3b873b273b372b821b321b1a5b563b263b372b1727132b276a19476837283658253829182518286328132))).map Grid.toRows)
private def box12112_14_gram360_run0 : Option (Grid 12) := box12112_14_gram360_run0Rows.map Grid.ofRows
private theorem box12112_14_gram360_run0_eq : (box12112_14_gram356_right.bind (run row12112Orientation.signs 23 0xb28686b3b873b273b372b821b321b1a5b563b263b372b1727132b276a19476837283658253829182518286328132)) = box12112_14_gram360_run0 := by decide +kernel

private theorem box12112_14_gram360_run : box12112_14_gram356_right.bind (run row12112Orientation.signs 23 0xb28686b3b873b273b372b821b321b1a5b563b263b372b1727132b276a19476837283658253829182518286328132) = box12112_14_gram360_run0 :=
  box12112_14_gram360_run0_eq

def box12112_14_gram360 : Tree 12 := .close 23 0xb28686b3b873b273b372b821b321b1a5b563b263b372b1727132b276a19476837283658253829182518286328132
private theorem box12112_14_gram360_checked : box12112_14_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram360_run (by decide +kernel)

def box12112_14_gram356 : Tree 12 := .split 14 0x72638690907170639021768391839362b16290628652653261326032 2 8 (-102264373771162) box12112_14_gram357 box12112_14_gram360
private theorem box12112_14_gram356_checked : box12112_14_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram356_run box12112_14_gram356_left_eq box12112_14_gram356_right_eq box12112_14_gram357_checked box12112_14_gram360_checked

def box12112_14_gram350 : Tree 12 := .split 6 0x927172838132513272302130 3 6 (3140040204500) box12112_14_gram351 box12112_14_gram356
private theorem box12112_14_gram350_checked : box12112_14_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram350_run box12112_14_gram350_left_eq box12112_14_gram350_right_eq box12112_14_gram351_checked box12112_14_gram356_checked

def box12112_14_gram346 : Tree 12 := .split 0 0x0 2 3 (70008932717713) box12112_14_gram347 box12112_14_gram350
private theorem box12112_14_gram346_checked : box12112_14_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram346_run box12112_14_gram346_left_eq box12112_14_gram346_right_eq box12112_14_gram347_checked box12112_14_gram350_checked

private def box12112_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram345_right.bind (run row12112Orientation.signs 4 0x7263428576838652))).map Grid.toRows)
private def box12112_14_gram361_run0 : Option (Grid 12) := box12112_14_gram361_run0Rows.map Grid.ofRows
private theorem box12112_14_gram361_run0_eq : (box12112_14_gram345_right.bind (run row12112Orientation.signs 4 0x7263428576838652)) = box12112_14_gram361_run0 := by decide +kernel

private theorem box12112_14_gram361_run : box12112_14_gram345_right.bind (run row12112Orientation.signs 4 0x7263428576838652) = box12112_14_gram361_run0 :=
  box12112_14_gram361_run0_eq

private def box12112_14_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram361_run0 0 0 2 3 (70008932717713) false).map Grid.toRows)
private def box12112_14_gram361_left : Option (Grid 12) := box12112_14_gram361_leftRows.map Grid.ofRows
private theorem box12112_14_gram361_left_eq : splitChild? row12112Orientation.signs box12112_14_gram361_run0 0 0 2 3 (70008932717713) false = box12112_14_gram361_left := by decide +kernel

private def box12112_14_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram361_run0 0 0 2 3 (70008932717713) true).map Grid.toRows)
private def box12112_14_gram361_right : Option (Grid 12) := box12112_14_gram361_rightRows.map Grid.ofRows
private theorem box12112_14_gram361_right_eq : splitChild? row12112Orientation.signs box12112_14_gram361_run0 0 0 2 3 (70008932717713) true = box12112_14_gram361_right := by decide +kernel

private def box12112_14_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram361_left.bind (run row12112Orientation.signs 22 0x6194918464536582548263828461425154969586538682638163918261825182863265328132613251322130))).map Grid.toRows)
private def box12112_14_gram362_run0 : Option (Grid 12) := box12112_14_gram362_run0Rows.map Grid.ofRows
private theorem box12112_14_gram362_run0_eq : (box12112_14_gram361_left.bind (run row12112Orientation.signs 22 0x6194918464536582548263828461425154969586538682638163918261825182863265328132613251322130)) = box12112_14_gram362_run0 := by decide +kernel

private theorem box12112_14_gram362_run : box12112_14_gram361_left.bind (run row12112Orientation.signs 22 0x6194918464536582548263828461425154969586538682638163918261825182863265328132613251322130) = box12112_14_gram362_run0 :=
  box12112_14_gram362_run0_eq

def box12112_14_gram362 : Tree 12 := .close 22 0x6194918464536582548263828461425154969586538682638163918261825182863265328132613251322130
private theorem box12112_14_gram362_checked : box12112_14_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram362_run (by decide +kernel)

private def box12112_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram361_right.bind (run row12112Orientation.signs 32 0x8431842143214310421042a581324031a2b8a8b5b873b563b26343b2b832b387b873b263b8326532b387b873b263b832b387b873b863b263b387b873b863b3875386b873b863b372653242105386b2767683728386322130))).map Grid.toRows)
private def box12112_14_gram363_run0 : Option (Grid 12) := box12112_14_gram363_run0Rows.map Grid.ofRows
private theorem box12112_14_gram363_run0_eq : (box12112_14_gram361_right.bind (run row12112Orientation.signs 32 0x8431842143214310421042a581324031a2b8a8b5b873b563b26343b2b832b387b873b263b8326532b387b873b263b832b387b873b863b263b387b873b863b3875386b873b863b372653242105386b2767683728386322130)) = box12112_14_gram363_run0 := by decide +kernel

private def box12112_14_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram363_run0.bind (run row12112Orientation.signs 12 0x8431842143214310421042a581324031a2b8a8b5b873b563))).map Grid.toRows)
private def box12112_14_gram363_run32 : Option (Grid 12) := box12112_14_gram363_run32Rows.map Grid.ofRows
private theorem box12112_14_gram363_run32_eq : (box12112_14_gram363_run0.bind (run row12112Orientation.signs 12 0x8431842143214310421042a581324031a2b8a8b5b873b563)) = box12112_14_gram363_run32 := by decide +kernel

private theorem box12112_14_gram363_run : box12112_14_gram361_right.bind (run row12112Orientation.signs 44 0x8431842143214310421042a581324031a2b8a8b5b873b563b26343b2b832b387b873b263b8326532b387b873b263b832b387b873b863b263b387b873b863b3875386b873b863b372653242105386b2767683728386322130) = box12112_14_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x8431842143214310421042a581324031a2b8a8b5b873b563b26343b2b832b387b873b263b8326532b387b873b263b832b387b873b863b263b387b873b863b3875386b873b863b372653242105386b2767683728386322130 box12112_14_gram363_run0_eq (box12112_14_gram363_run32_eq)

def box12112_14_gram363 : Tree 12 := .close 44 0x8431842143214310421042a581324031a2b8a8b5b873b563b26343b2b832b387b873b263b8326532b387b873b263b832b387b873b863b263b387b873b863b3875386b873b863b372653242105386b2767683728386322130
private theorem box12112_14_gram363_checked : box12112_14_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram363_run (by decide +kernel)

def box12112_14_gram361 : Tree 12 := .split 4 0x7263428576838652 2 3 (70008932717713) box12112_14_gram362 box12112_14_gram363
private theorem box12112_14_gram361_checked : box12112_14_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram361_run box12112_14_gram361_left_eq box12112_14_gram361_right_eq box12112_14_gram362_checked box12112_14_gram363_checked

def box12112_14_gram345 : Tree 12 := .split 4 0x5120506365326032 2 8 (-90676120585679) box12112_14_gram346 box12112_14_gram361
private theorem box12112_14_gram345_checked : box12112_14_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram345_run box12112_14_gram345_left_eq box12112_14_gram345_right_eq box12112_14_gram346_checked box12112_14_gram361_checked

def box12112_14_gram321 : Tree 12 := .split 0 0x0 3 6 (-8825760515265) box12112_14_gram322 box12112_14_gram345
theorem box12112_14_gram321_checked : box12112_14_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram315_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram321_run box12112_14_gram321_left_eq box12112_14_gram321_right_eq box12112_14_gram322_checked box12112_14_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
