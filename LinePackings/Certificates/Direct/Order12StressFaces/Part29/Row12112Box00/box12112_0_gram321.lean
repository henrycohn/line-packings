module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_0_gram321_run : box12112_0_gram237_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram237_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram237_right

private def box12112_0_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram237_right 0 0 2 3 (80807705409799) false).map Grid.toRows)
private def box12112_0_gram321_left : Option (Grid 12) := box12112_0_gram321_leftRows.map Grid.ofRows
private theorem box12112_0_gram321_left_eq : splitChild? row12112Orientation.signs box12112_0_gram237_right 0 0 2 3 (80807705409799) false = box12112_0_gram321_left := by decide +kernel

private def box12112_0_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram237_right 0 0 2 3 (80807705409799) true).map Grid.toRows)
private def box12112_0_gram321_right : Option (Grid 12) := box12112_0_gram321_rightRows.map Grid.ofRows
private theorem box12112_0_gram321_right_eq : splitChild? row12112Orientation.signs box12112_0_gram237_right 0 0 2 3 (80807705409799) true = box12112_0_gram321_right := by decide +kernel

private theorem box12112_0_gram322_run : box12112_0_gram321_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram321_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram321_left

private def box12112_0_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram321_left 0 0 3 6 (58091849134409) false).map Grid.toRows)
private def box12112_0_gram322_left : Option (Grid 12) := box12112_0_gram322_leftRows.map Grid.ofRows
private theorem box12112_0_gram322_left_eq : splitChild? row12112Orientation.signs box12112_0_gram321_left 0 0 3 6 (58091849134409) false = box12112_0_gram322_left := by decide +kernel

private def box12112_0_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram321_left 0 0 3 6 (58091849134409) true).map Grid.toRows)
private def box12112_0_gram322_right : Option (Grid 12) := box12112_0_gram322_rightRows.map Grid.ofRows
private theorem box12112_0_gram322_right_eq : splitChild? row12112Orientation.signs box12112_0_gram321_left 0 0 3 6 (58091849134409) true = box12112_0_gram322_right := by decide +kernel

private def box12112_0_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram322_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_0_gram323_run0 : Option (Grid 12) := box12112_0_gram323_run0Rows.map Grid.ofRows
private theorem box12112_0_gram323_run0_eq : (box12112_0_gram322_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_0_gram323_run0 := by decide +kernel

private theorem box12112_0_gram323_run : box12112_0_gram322_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_0_gram323_run0 :=
  box12112_0_gram323_run0_eq

private def box12112_0_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram323_run0 0 0 2 8 (-64910585954576) false).map Grid.toRows)
private def box12112_0_gram323_left : Option (Grid 12) := box12112_0_gram323_leftRows.map Grid.ofRows
private theorem box12112_0_gram323_left_eq : splitChild? row12112Orientation.signs box12112_0_gram323_run0 0 0 2 8 (-64910585954576) false = box12112_0_gram323_left := by decide +kernel

private def box12112_0_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram323_run0 0 0 2 8 (-64910585954576) true).map Grid.toRows)
private def box12112_0_gram323_right : Option (Grid 12) := box12112_0_gram323_rightRows.map Grid.ofRows
private theorem box12112_0_gram323_right_eq : splitChild? row12112Orientation.signs box12112_0_gram323_run0 0 0 2 8 (-64910585954576) true = box12112_0_gram323_right := by decide +kernel

private theorem box12112_0_gram324_run : box12112_0_gram323_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram323_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram323_left

private def box12112_0_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram323_left 0 0 2 3 (47208791741854) false).map Grid.toRows)
private def box12112_0_gram324_left : Option (Grid 12) := box12112_0_gram324_leftRows.map Grid.ofRows
private theorem box12112_0_gram324_left_eq : splitChild? row12112Orientation.signs box12112_0_gram323_left 0 0 2 3 (47208791741854) false = box12112_0_gram324_left := by decide +kernel

private def box12112_0_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram323_left 0 0 2 3 (47208791741854) true).map Grid.toRows)
private def box12112_0_gram324_right : Option (Grid 12) := box12112_0_gram324_rightRows.map Grid.ofRows
private theorem box12112_0_gram324_right_eq : splitChild? row12112Orientation.signs box12112_0_gram323_left 0 0 2 3 (47208791741854) true = box12112_0_gram324_right := by decide +kernel

private def box12112_0_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram324_left.bind (run row12112Orientation.signs 3 0x638286526532))).map Grid.toRows)
private def box12112_0_gram325_run0 : Option (Grid 12) := box12112_0_gram325_run0Rows.map Grid.ofRows
private theorem box12112_0_gram325_run0_eq : (box12112_0_gram324_left.bind (run row12112Orientation.signs 3 0x638286526532)) = box12112_0_gram325_run0 := by decide +kernel

private theorem box12112_0_gram325_run : box12112_0_gram324_left.bind (run row12112Orientation.signs 3 0x638286526532) = box12112_0_gram325_run0 :=
  box12112_0_gram325_run0_eq

def box12112_0_gram325 : Tree 12 := .close 3 0x638286526532
private theorem box12112_0_gram325_checked : box12112_0_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram325_run (by decide +kernel)

private def box12112_0_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram324_right.bind (run row12112Orientation.signs 5 0x51628652653261322130))).map Grid.toRows)
private def box12112_0_gram326_run0 : Option (Grid 12) := box12112_0_gram326_run0Rows.map Grid.ofRows
private theorem box12112_0_gram326_run0_eq : (box12112_0_gram324_right.bind (run row12112Orientation.signs 5 0x51628652653261322130)) = box12112_0_gram326_run0 := by decide +kernel

private theorem box12112_0_gram326_run : box12112_0_gram324_right.bind (run row12112Orientation.signs 5 0x51628652653261322130) = box12112_0_gram326_run0 :=
  box12112_0_gram326_run0_eq

private def box12112_0_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram326_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram326_left : Option (Grid 12) := box12112_0_gram326_leftRows.map Grid.ofRows
private theorem box12112_0_gram326_left_eq : splitChild? row12112Orientation.signs box12112_0_gram326_run0 0 0 3 6 (33778390474814) false = box12112_0_gram326_left := by decide +kernel

private def box12112_0_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram326_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram326_right : Option (Grid 12) := box12112_0_gram326_rightRows.map Grid.ofRows
private theorem box12112_0_gram326_right_eq : splitChild? row12112Orientation.signs box12112_0_gram326_run0 0 0 3 6 (33778390474814) true = box12112_0_gram326_right := by decide +kernel

private def box12112_0_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram326_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_0_gram327_run0 : Option (Grid 12) := box12112_0_gram327_run0Rows.map Grid.ofRows
private theorem box12112_0_gram327_run0_eq : (box12112_0_gram326_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_0_gram327_run0 := by decide +kernel

private theorem box12112_0_gram327_run : box12112_0_gram326_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_0_gram327_run0 :=
  box12112_0_gram327_run0_eq

private def box12112_0_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram327_run0 0 0 2 8 (-86850912768761) false).map Grid.toRows)
private def box12112_0_gram327_left : Option (Grid 12) := box12112_0_gram327_leftRows.map Grid.ofRows
private theorem box12112_0_gram327_left_eq : splitChild? row12112Orientation.signs box12112_0_gram327_run0 0 0 2 8 (-86850912768761) false = box12112_0_gram327_left := by decide +kernel

private def box12112_0_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram327_run0 0 0 2 8 (-86850912768761) true).map Grid.toRows)
private def box12112_0_gram327_right : Option (Grid 12) := box12112_0_gram327_rightRows.map Grid.ofRows
private theorem box12112_0_gram327_right_eq : splitChild? row12112Orientation.signs box12112_0_gram327_run0 0 0 2 8 (-86850912768761) true = box12112_0_gram327_right := by decide +kernel

private theorem box12112_0_gram328_run : box12112_0_gram327_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram327_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram327_left

private def box12112_0_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram327_left 0 0 2 3 (64008248575826) false).map Grid.toRows)
private def box12112_0_gram328_left : Option (Grid 12) := box12112_0_gram328_leftRows.map Grid.ofRows
private theorem box12112_0_gram328_left_eq : splitChild? row12112Orientation.signs box12112_0_gram327_left 0 0 2 3 (64008248575826) false = box12112_0_gram328_left := by decide +kernel

private def box12112_0_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram327_left 0 0 2 3 (64008248575826) true).map Grid.toRows)
private def box12112_0_gram328_right : Option (Grid 12) := box12112_0_gram328_rightRows.map Grid.ofRows
private theorem box12112_0_gram328_right_eq : splitChild? row12112Orientation.signs box12112_0_gram327_left 0 0 2 3 (64008248575826) true = box12112_0_gram328_right := by decide +kernel

private def box12112_0_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram328_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_0_gram329_run0 : Option (Grid 12) := box12112_0_gram329_run0Rows.map Grid.ofRows
private theorem box12112_0_gram329_run0_eq : (box12112_0_gram328_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_0_gram329_run0 := by decide +kernel

private theorem box12112_0_gram329_run : box12112_0_gram328_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_0_gram329_run0 :=
  box12112_0_gram329_run0_eq

def box12112_0_gram329 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_0_gram329_checked : box12112_0_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram329_run (by decide +kernel)

private def box12112_0_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram328_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372653271325386b276a19476837283726391825182b1628632813251322130))).map Grid.toRows)
private def box12112_0_gram330_run0 : Option (Grid 12) := box12112_0_gram330_run0Rows.map Grid.ofRows
private theorem box12112_0_gram330_run0_eq : (box12112_0_gram328_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372653271325386b276a19476837283726391825182b1628632813251322130)) = box12112_0_gram330_run0 := by decide +kernel

private theorem box12112_0_gram330_run : box12112_0_gram328_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b263b372653271325386b276a19476837283726391825182b1628632813251322130) = box12112_0_gram330_run0 :=
  box12112_0_gram330_run0_eq

def box12112_0_gram330 : Tree 12 := .close 20 0x21b7b1a5b563b263b372653271325386b276a19476837283726391825182b1628632813251322130
private theorem box12112_0_gram330_checked : box12112_0_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram330_run (by decide +kernel)

def box12112_0_gram328 : Tree 12 := .split 0 0x0 2 3 (64008248575826) box12112_0_gram329 box12112_0_gram330
private theorem box12112_0_gram328_checked : box12112_0_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram328_run box12112_0_gram328_left_eq box12112_0_gram328_right_eq box12112_0_gram329_checked box12112_0_gram330_checked

private def box12112_0_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram327_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_0_gram331_run0 : Option (Grid 12) := box12112_0_gram331_run0Rows.map Grid.ofRows
private theorem box12112_0_gram331_run0_eq : (box12112_0_gram327_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_0_gram331_run0 := by decide +kernel

private theorem box12112_0_gram331_run : box12112_0_gram327_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_0_gram331_run0 :=
  box12112_0_gram331_run0_eq

def box12112_0_gram331 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_0_gram331_checked : box12112_0_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram327_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram331_run (by decide +kernel)

def box12112_0_gram327 : Tree 12 := .split 1 0x7683 2 8 (-86850912768761) box12112_0_gram328 box12112_0_gram331
private theorem box12112_0_gram327_checked : box12112_0_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram327_run box12112_0_gram327_left_eq box12112_0_gram327_right_eq box12112_0_gram328_checked box12112_0_gram331_checked

private def box12112_0_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram326_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_0_gram332_run0 : Option (Grid 12) := box12112_0_gram332_run0Rows.map Grid.ofRows
private theorem box12112_0_gram332_run0_eq : (box12112_0_gram326_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_0_gram332_run0 := by decide +kernel

private theorem box12112_0_gram332_run : box12112_0_gram326_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_0_gram332_run0 :=
  box12112_0_gram332_run0_eq

private def box12112_0_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram332_run0 0 0 2 8 (-86850912768761) false).map Grid.toRows)
private def box12112_0_gram332_left : Option (Grid 12) := box12112_0_gram332_leftRows.map Grid.ofRows
private theorem box12112_0_gram332_left_eq : splitChild? row12112Orientation.signs box12112_0_gram332_run0 0 0 2 8 (-86850912768761) false = box12112_0_gram332_left := by decide +kernel

private def box12112_0_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram332_run0 0 0 2 8 (-86850912768761) true).map Grid.toRows)
private def box12112_0_gram332_right : Option (Grid 12) := box12112_0_gram332_rightRows.map Grid.ofRows
private theorem box12112_0_gram332_right_eq : splitChild? row12112Orientation.signs box12112_0_gram332_run0 0 0 2 8 (-86850912768761) true = box12112_0_gram332_right := by decide +kernel

private theorem box12112_0_gram333_run : box12112_0_gram332_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram332_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram332_left

private def box12112_0_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram332_left 0 0 2 3 (64008248575826) false).map Grid.toRows)
private def box12112_0_gram333_left : Option (Grid 12) := box12112_0_gram333_leftRows.map Grid.ofRows
private theorem box12112_0_gram333_left_eq : splitChild? row12112Orientation.signs box12112_0_gram332_left 0 0 2 3 (64008248575826) false = box12112_0_gram333_left := by decide +kernel

private def box12112_0_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram332_left 0 0 2 3 (64008248575826) true).map Grid.toRows)
private def box12112_0_gram333_right : Option (Grid 12) := box12112_0_gram333_rightRows.map Grid.ofRows
private theorem box12112_0_gram333_right_eq : splitChild? row12112Orientation.signs box12112_0_gram332_left 0 0 2 3 (64008248575826) true = box12112_0_gram333_right := by decide +kernel

private def box12112_0_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram333_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_0_gram334_run0 : Option (Grid 12) := box12112_0_gram334_run0Rows.map Grid.ofRows
private theorem box12112_0_gram334_run0_eq : (box12112_0_gram333_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_0_gram334_run0 := by decide +kernel

private theorem box12112_0_gram334_run : box12112_0_gram333_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_0_gram334_run0 :=
  box12112_0_gram334_run0_eq

def box12112_0_gram334 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_0_gram334_checked : box12112_0_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram333_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram334_run (by decide +kernel)

private def box12112_0_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram333_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b372b1729162653271325132538692867283b26372639182b1628632813261322130))).map Grid.toRows)
private def box12112_0_gram335_run0 : Option (Grid 12) := box12112_0_gram335_run0Rows.map Grid.ofRows
private theorem box12112_0_gram335_run0_eq : (box12112_0_gram333_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b372b1729162653271325132538692867283b26372639182b1628632813261322130)) = box12112_0_gram335_run0 := by decide +kernel

private theorem box12112_0_gram335_run : box12112_0_gram333_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563b372b1729162653271325132538692867283b26372639182b1628632813261322130) = box12112_0_gram335_run0 :=
  box12112_0_gram335_run0_eq

def box12112_0_gram335 : Tree 12 := .close 20 0xb1a5a194b563b372b1729162653271325132538692867283b26372639182b1628632813261322130
private theorem box12112_0_gram335_checked : box12112_0_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram333_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram335_run (by decide +kernel)

def box12112_0_gram333 : Tree 12 := .split 0 0x0 2 3 (64008248575826) box12112_0_gram334 box12112_0_gram335
private theorem box12112_0_gram333_checked : box12112_0_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram333_run box12112_0_gram333_left_eq box12112_0_gram333_right_eq box12112_0_gram334_checked box12112_0_gram335_checked

private def box12112_0_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram332_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_0_gram336_run0 : Option (Grid 12) := box12112_0_gram336_run0Rows.map Grid.ofRows
private theorem box12112_0_gram336_run0_eq : (box12112_0_gram332_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_0_gram336_run0 := by decide +kernel

private theorem box12112_0_gram336_run : box12112_0_gram332_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_0_gram336_run0 :=
  box12112_0_gram336_run0_eq

def box12112_0_gram336 : Tree 12 := .close 1 0x8632
private theorem box12112_0_gram336_checked : box12112_0_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram336_run (by decide +kernel)

def box12112_0_gram332 : Tree 12 := .split 3 0x768386526532 2 8 (-86850912768761) box12112_0_gram333 box12112_0_gram336
private theorem box12112_0_gram332_checked : box12112_0_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram332_run box12112_0_gram332_left_eq box12112_0_gram332_right_eq box12112_0_gram333_checked box12112_0_gram336_checked

def box12112_0_gram326 : Tree 12 := .split 5 0x51628652653261322130 3 6 (33778390474814) box12112_0_gram327 box12112_0_gram332
private theorem box12112_0_gram326_checked : box12112_0_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram326_run box12112_0_gram326_left_eq box12112_0_gram326_right_eq box12112_0_gram327_checked box12112_0_gram332_checked

def box12112_0_gram324 : Tree 12 := .split 0 0x0 2 3 (47208791741854) box12112_0_gram325 box12112_0_gram326
private theorem box12112_0_gram324_checked : box12112_0_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram324_run box12112_0_gram324_left_eq box12112_0_gram324_right_eq box12112_0_gram325_checked box12112_0_gram326_checked

private def box12112_0_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram323_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_0_gram337_run0 : Option (Grid 12) := box12112_0_gram337_run0Rows.map Grid.ofRows
private theorem box12112_0_gram337_run0_eq : (box12112_0_gram323_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_0_gram337_run0 := by decide +kernel

private theorem box12112_0_gram337_run : box12112_0_gram323_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_0_gram337_run0 :=
  box12112_0_gram337_run0_eq

def box12112_0_gram337 : Tree 12 := .close 2 0x86528632
private theorem box12112_0_gram337_checked : box12112_0_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram337_run (by decide +kernel)

def box12112_0_gram323 : Tree 12 := .split 3 0x613065326032 2 8 (-64910585954576) box12112_0_gram324 box12112_0_gram337
private theorem box12112_0_gram323_checked : box12112_0_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram323_run box12112_0_gram323_left_eq box12112_0_gram323_right_eq box12112_0_gram324_checked box12112_0_gram337_checked

private theorem box12112_0_gram338_run : box12112_0_gram322_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram322_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram322_right

private def box12112_0_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram322_right 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram338_left : Option (Grid 12) := box12112_0_gram338_leftRows.map Grid.ofRows
private theorem box12112_0_gram338_left_eq : splitChild? row12112Orientation.signs box12112_0_gram322_right 0 0 2 8 (-61200558828428) false = box12112_0_gram338_left := by decide +kernel

private def box12112_0_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram322_right 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram338_right : Option (Grid 12) := box12112_0_gram338_rightRows.map Grid.ofRows
private theorem box12112_0_gram338_right_eq : splitChild? row12112Orientation.signs box12112_0_gram322_right 0 0 2 8 (-61200558828428) true = box12112_0_gram338_right := by decide +kernel

private theorem box12112_0_gram339_run : box12112_0_gram338_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram338_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram338_left

private def box12112_0_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram338_left 0 0 2 3 (47208791741854) false).map Grid.toRows)
private def box12112_0_gram339_left : Option (Grid 12) := box12112_0_gram339_leftRows.map Grid.ofRows
private theorem box12112_0_gram339_left_eq : splitChild? row12112Orientation.signs box12112_0_gram338_left 0 0 2 3 (47208791741854) false = box12112_0_gram339_left := by decide +kernel

private def box12112_0_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram338_left 0 0 2 3 (47208791741854) true).map Grid.toRows)
private def box12112_0_gram339_right : Option (Grid 12) := box12112_0_gram339_rightRows.map Grid.ofRows
private theorem box12112_0_gram339_right_eq : splitChild? row12112Orientation.signs box12112_0_gram338_left 0 0 2 3 (47208791741854) true = box12112_0_gram339_right := by decide +kernel

private def box12112_0_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram339_left.bind (run row12112Orientation.signs 5 0x80628652863265326032))).map Grid.toRows)
private def box12112_0_gram340_run0 : Option (Grid 12) := box12112_0_gram340_run0Rows.map Grid.ofRows
private theorem box12112_0_gram340_run0_eq : (box12112_0_gram339_left.bind (run row12112Orientation.signs 5 0x80628652863265326032)) = box12112_0_gram340_run0 := by decide +kernel

private theorem box12112_0_gram340_run : box12112_0_gram339_left.bind (run row12112Orientation.signs 5 0x80628652863265326032) = box12112_0_gram340_run0 :=
  box12112_0_gram340_run0_eq

def box12112_0_gram340 : Tree 12 := .close 5 0x80628652863265326032
private theorem box12112_0_gram340_checked : box12112_0_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram340_run (by decide +kernel)

private def box12112_0_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram339_right.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box12112_0_gram341_run0 : Option (Grid 12) := box12112_0_gram341_run0Rows.map Grid.ofRows
private theorem box12112_0_gram341_run0_eq : (box12112_0_gram339_right.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_0_gram341_run0 := by decide +kernel

private theorem box12112_0_gram341_run : box12112_0_gram339_right.bind (run row12112Orientation.signs 2 0x60322130) = box12112_0_gram341_run0 :=
  box12112_0_gram341_run0_eq

private def box12112_0_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram341_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram341_left : Option (Grid 12) := box12112_0_gram341_leftRows.map Grid.ofRows
private theorem box12112_0_gram341_left_eq : splitChild? row12112Orientation.signs box12112_0_gram341_run0 0 0 3 6 (82405307794004) false = box12112_0_gram341_left := by decide +kernel

private def box12112_0_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram341_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram341_right : Option (Grid 12) := box12112_0_gram341_rightRows.map Grid.ofRows
private theorem box12112_0_gram341_right_eq : splitChild? row12112Orientation.signs box12112_0_gram341_run0 0 0 3 6 (82405307794004) true = box12112_0_gram341_right := by decide +kernel

private def box12112_0_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram341_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532))).map Grid.toRows)
private def box12112_0_gram342_run0 : Option (Grid 12) := box12112_0_gram342_run0Rows.map Grid.ofRows
private theorem box12112_0_gram342_run0_eq : (box12112_0_gram341_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532)) = box12112_0_gram342_run0 := by decide +kernel

private theorem box12112_0_gram342_run : box12112_0_gram341_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532) = box12112_0_gram342_run0 :=
  box12112_0_gram342_run0_eq

private def box12112_0_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram342_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram342_left : Option (Grid 12) := box12112_0_gram342_leftRows.map Grid.ofRows
private theorem box12112_0_gram342_left_eq : splitChild? row12112Orientation.signs box12112_0_gram342_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram342_left := by decide +kernel

private def box12112_0_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram342_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram342_right : Option (Grid 12) := box12112_0_gram342_rightRows.map Grid.ofRows
private theorem box12112_0_gram342_right_eq : splitChild? row12112Orientation.signs box12112_0_gram342_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram342_right := by decide +kernel

private def box12112_0_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram342_left.bind (run row12112Orientation.signs 32 0xb432432121304298b38784969286328642a5b863b263826363828632a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b372b832b263b3727283))).map Grid.toRows)
private def box12112_0_gram343_run0 : Option (Grid 12) := box12112_0_gram343_run0Rows.map Grid.ofRows
private theorem box12112_0_gram343_run0_eq : (box12112_0_gram342_left.bind (run row12112Orientation.signs 32 0xb432432121304298b38784969286328642a5b863b263826363828632a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b372b832b263b3727283)) = box12112_0_gram343_run0 := by decide +kernel

private def box12112_0_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram343_run0.bind (run row12112Orientation.signs 2 0xb4324321))).map Grid.toRows)
private def box12112_0_gram343_run32 : Option (Grid 12) := box12112_0_gram343_run32Rows.map Grid.ofRows
private theorem box12112_0_gram343_run32_eq : (box12112_0_gram343_run0.bind (run row12112Orientation.signs 2 0xb4324321)) = box12112_0_gram343_run32 := by decide +kernel

private theorem box12112_0_gram343_run : box12112_0_gram342_left.bind (run row12112Orientation.signs 34 0xb432432121304298b38784969286328642a5b863b263826363828632a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b372b832b263b3727283) = box12112_0_gram343_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb432432121304298b38784969286328642a5b863b263826363828632a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b372b832b263b3727283 box12112_0_gram343_run0_eq (box12112_0_gram343_run32_eq)

def box12112_0_gram343 : Tree 12 := .close 34 0xb432432121304298b38784969286328642a5b863b263826363828632a2b8b387a8b586b3b873b563b263b832b387b873b263b832b387b873b263b372b832b263b3727283
private theorem box12112_0_gram343_checked : box12112_0_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram343_run (by decide +kernel)

private def box12112_0_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram342_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_0_gram344_run0 : Option (Grid 12) := box12112_0_gram344_run0Rows.map Grid.ofRows
private theorem box12112_0_gram344_run0_eq : (box12112_0_gram342_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_0_gram344_run0 := by decide +kernel

private theorem box12112_0_gram344_run : box12112_0_gram342_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_0_gram344_run0 :=
  box12112_0_gram344_run0_eq

def box12112_0_gram344 : Tree 12 := .close 2 0x86328620
private theorem box12112_0_gram344_checked : box12112_0_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram344_run (by decide +kernel)

def box12112_0_gram342 : Tree 12 := .split 7 0x7285756372637683b26386526532 2 8 (-84995899205687) box12112_0_gram343 box12112_0_gram344
private theorem box12112_0_gram342_checked : box12112_0_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram341_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram342_run box12112_0_gram342_left_eq box12112_0_gram342_right_eq box12112_0_gram343_checked box12112_0_gram344_checked

private def box12112_0_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram341_right.bind (run row12112Orientation.signs 12 0x318281328231813081628062865286326532613260326130))).map Grid.toRows)
private def box12112_0_gram345_run0 : Option (Grid 12) := box12112_0_gram345_run0Rows.map Grid.ofRows
private theorem box12112_0_gram345_run0_eq : (box12112_0_gram341_right.bind (run row12112Orientation.signs 12 0x318281328231813081628062865286326532613260326130)) = box12112_0_gram345_run0 := by decide +kernel

private theorem box12112_0_gram345_run : box12112_0_gram341_right.bind (run row12112Orientation.signs 12 0x318281328231813081628062865286326532613260326130) = box12112_0_gram345_run0 :=
  box12112_0_gram345_run0_eq

def box12112_0_gram345 : Tree 12 := .close 12 0x318281328231813081628062865286326532613260326130
private theorem box12112_0_gram345_checked : box12112_0_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram345_run (by decide +kernel)

def box12112_0_gram341 : Tree 12 := .split 2 0x60322130 3 6 (82405307794004) box12112_0_gram342 box12112_0_gram345
private theorem box12112_0_gram341_checked : box12112_0_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram339_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram341_run box12112_0_gram341_left_eq box12112_0_gram341_right_eq box12112_0_gram342_checked box12112_0_gram345_checked

def box12112_0_gram339 : Tree 12 := .split 0 0x0 2 3 (47208791741854) box12112_0_gram340 box12112_0_gram341
private theorem box12112_0_gram339_checked : box12112_0_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram338_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram339_run box12112_0_gram339_left_eq box12112_0_gram339_right_eq box12112_0_gram340_checked box12112_0_gram341_checked

private def box12112_0_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram338_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_0_gram346_run0 : Option (Grid 12) := box12112_0_gram346_run0Rows.map Grid.ofRows
private theorem box12112_0_gram346_run0_eq : (box12112_0_gram338_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_0_gram346_run0 := by decide +kernel

private theorem box12112_0_gram346_run : box12112_0_gram338_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_0_gram346_run0 :=
  box12112_0_gram346_run0_eq

private def box12112_0_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram346_run0 0 0 2 3 (47208791741854) false).map Grid.toRows)
private def box12112_0_gram346_left : Option (Grid 12) := box12112_0_gram346_leftRows.map Grid.ofRows
private theorem box12112_0_gram346_left_eq : splitChild? row12112Orientation.signs box12112_0_gram346_run0 0 0 2 3 (47208791741854) false = box12112_0_gram346_left := by decide +kernel

private def box12112_0_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram346_run0 0 0 2 3 (47208791741854) true).map Grid.toRows)
private def box12112_0_gram346_right : Option (Grid 12) := box12112_0_gram346_rightRows.map Grid.ofRows
private theorem box12112_0_gram346_right_eq : splitChild? row12112Orientation.signs box12112_0_gram346_run0 0 0 2 3 (47208791741854) true = box12112_0_gram346_right := by decide +kernel

private def box12112_0_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram346_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_0_gram347_run0 : Option (Grid 12) := box12112_0_gram347_run0Rows.map Grid.ofRows
private theorem box12112_0_gram347_run0_eq : (box12112_0_gram346_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_0_gram347_run0 := by decide +kernel

private theorem box12112_0_gram347_run : box12112_0_gram346_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_0_gram347_run0 :=
  box12112_0_gram347_run0_eq

def box12112_0_gram347 : Tree 12 := .close 2 0x63526532
private theorem box12112_0_gram347_checked : box12112_0_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram347_run (by decide +kernel)

private def box12112_0_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram346_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_0_gram348_run0 : Option (Grid 12) := box12112_0_gram348_run0Rows.map Grid.ofRows
private theorem box12112_0_gram348_run0_eq : (box12112_0_gram346_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_0_gram348_run0 := by decide +kernel

private theorem box12112_0_gram348_run : box12112_0_gram346_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_0_gram348_run0 :=
  box12112_0_gram348_run0_eq

def box12112_0_gram348 : Tree 12 := .close 3 0x865286326532
private theorem box12112_0_gram348_checked : box12112_0_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram348_run (by decide +kernel)

def box12112_0_gram346 : Tree 12 := .split 1 0x6582 2 3 (47208791741854) box12112_0_gram347 box12112_0_gram348
private theorem box12112_0_gram346_checked : box12112_0_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram338_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram346_run box12112_0_gram346_left_eq box12112_0_gram346_right_eq box12112_0_gram347_checked box12112_0_gram348_checked

def box12112_0_gram338 : Tree 12 := .split 0 0x0 2 8 (-61200558828428) box12112_0_gram339 box12112_0_gram346
private theorem box12112_0_gram338_checked : box12112_0_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram338_run box12112_0_gram338_left_eq box12112_0_gram338_right_eq box12112_0_gram339_checked box12112_0_gram346_checked

def box12112_0_gram322 : Tree 12 := .split 0 0x0 3 6 (58091849134409) box12112_0_gram323 box12112_0_gram338
private theorem box12112_0_gram322_checked : box12112_0_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram322_run box12112_0_gram322_left_eq box12112_0_gram322_right_eq box12112_0_gram323_checked box12112_0_gram338_checked

private def box12112_0_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram321_right.bind (run row12112Orientation.signs 18 0x865251323210213032105162653261322130321021303210213061203210603272302130))).map Grid.toRows)
private def box12112_0_gram349_run0 : Option (Grid 12) := box12112_0_gram349_run0Rows.map Grid.ofRows
private theorem box12112_0_gram349_run0_eq : (box12112_0_gram321_right.bind (run row12112Orientation.signs 18 0x865251323210213032105162653261322130321021303210213061203210603272302130)) = box12112_0_gram349_run0 := by decide +kernel

private theorem box12112_0_gram349_run : box12112_0_gram321_right.bind (run row12112Orientation.signs 18 0x865251323210213032105162653261322130321021303210213061203210603272302130) = box12112_0_gram349_run0 :=
  box12112_0_gram349_run0_eq

private def box12112_0_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram349_run0 0 0 3 6 (58091849134409) false).map Grid.toRows)
private def box12112_0_gram349_left : Option (Grid 12) := box12112_0_gram349_leftRows.map Grid.ofRows
private theorem box12112_0_gram349_left_eq : splitChild? row12112Orientation.signs box12112_0_gram349_run0 0 0 3 6 (58091849134409) false = box12112_0_gram349_left := by decide +kernel

private def box12112_0_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram349_run0 0 0 3 6 (58091849134409) true).map Grid.toRows)
private def box12112_0_gram349_right : Option (Grid 12) := box12112_0_gram349_rightRows.map Grid.ofRows
private theorem box12112_0_gram349_right_eq : splitChild? row12112Orientation.signs box12112_0_gram349_run0 0 0 3 6 (58091849134409) true = box12112_0_gram349_right := by decide +kernel

private theorem box12112_0_gram350_run : box12112_0_gram349_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram349_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram349_left

private def box12112_0_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram349_left 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram350_left : Option (Grid 12) := box12112_0_gram350_leftRows.map Grid.ofRows
private theorem box12112_0_gram350_left_eq : splitChild? row12112Orientation.signs box12112_0_gram349_left 0 0 2 8 (-61200558828428) false = box12112_0_gram350_left := by decide +kernel

private def box12112_0_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram349_left 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram350_right : Option (Grid 12) := box12112_0_gram350_rightRows.map Grid.ofRows
private theorem box12112_0_gram350_right_eq : splitChild? row12112Orientation.signs box12112_0_gram349_left 0 0 2 8 (-61200558828428) true = box12112_0_gram350_right := by decide +kernel

private def box12112_0_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram350_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_0_gram351_run0 : Option (Grid 12) := box12112_0_gram351_run0Rows.map Grid.ofRows
private theorem box12112_0_gram351_run0_eq : (box12112_0_gram350_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_0_gram351_run0 := by decide +kernel

private theorem box12112_0_gram351_run : box12112_0_gram350_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_0_gram351_run0 :=
  box12112_0_gram351_run0_eq

private def box12112_0_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram351_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram351_left : Option (Grid 12) := box12112_0_gram351_leftRows.map Grid.ofRows
private theorem box12112_0_gram351_left_eq : splitChild? row12112Orientation.signs box12112_0_gram351_run0 0 0 3 6 (33778390474814) false = box12112_0_gram351_left := by decide +kernel

private def box12112_0_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram351_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram351_right : Option (Grid 12) := box12112_0_gram351_rightRows.map Grid.ofRows
private theorem box12112_0_gram351_right_eq : splitChild? row12112Orientation.signs box12112_0_gram351_run0 0 0 3 6 (33778390474814) true = box12112_0_gram351_right := by decide +kernel

private def box12112_0_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram351_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032))).map Grid.toRows)
private def box12112_0_gram352_run0 : Option (Grid 12) := box12112_0_gram352_run0Rows.map Grid.ofRows
private theorem box12112_0_gram352_run0_eq : (box12112_0_gram351_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032)) = box12112_0_gram352_run0 := by decide +kernel

private theorem box12112_0_gram352_run : box12112_0_gram351_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032) = box12112_0_gram352_run0 :=
  box12112_0_gram352_run0_eq

private def box12112_0_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram352_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram352_left : Option (Grid 12) := box12112_0_gram352_leftRows.map Grid.ofRows
private theorem box12112_0_gram352_left_eq : splitChild? row12112Orientation.signs box12112_0_gram352_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram352_left := by decide +kernel

private def box12112_0_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram352_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram352_right : Option (Grid 12) := box12112_0_gram352_rightRows.map Grid.ofRows
private theorem box12112_0_gram352_right_eq : splitChild? row12112Orientation.signs box12112_0_gram352_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram352_right := by decide +kernel

private def box12112_0_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram352_left.bind (run row12112Orientation.signs 4 0x9071918392718132))).map Grid.toRows)
private def box12112_0_gram353_run0 : Option (Grid 12) := box12112_0_gram353_run0Rows.map Grid.ofRows
private theorem box12112_0_gram353_run0_eq : (box12112_0_gram352_left.bind (run row12112Orientation.signs 4 0x9071918392718132)) = box12112_0_gram353_run0 := by decide +kernel

private theorem box12112_0_gram353_run : box12112_0_gram352_left.bind (run row12112Orientation.signs 4 0x9071918392718132) = box12112_0_gram353_run0 :=
  box12112_0_gram353_run0_eq

private def box12112_0_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram353_run0 0 0 3 6 (21621661145016) false).map Grid.toRows)
private def box12112_0_gram353_left : Option (Grid 12) := box12112_0_gram353_leftRows.map Grid.ofRows
private theorem box12112_0_gram353_left_eq : splitChild? row12112Orientation.signs box12112_0_gram353_run0 0 0 3 6 (21621661145016) false = box12112_0_gram353_left := by decide +kernel

private def box12112_0_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram353_run0 0 0 3 6 (21621661145016) true).map Grid.toRows)
private def box12112_0_gram353_right : Option (Grid 12) := box12112_0_gram353_rightRows.map Grid.ofRows
private theorem box12112_0_gram353_right_eq : splitChild? row12112Orientation.signs box12112_0_gram353_run0 0 0 3 6 (21621661145016) true = box12112_0_gram353_right := by decide +kernel

private def box12112_0_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram353_left.bind (run row12112Orientation.signs 32 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b8639063806365825182b3729362813292719071869064808173b2638063b37271327032907186907283726390638063706393628632907186907683b2637063653261326032))).map Grid.toRows)
private def box12112_0_gram354_run0 : Option (Grid 12) := box12112_0_gram354_run0Rows.map Grid.ofRows
private theorem box12112_0_gram354_run0_eq : (box12112_0_gram353_left.bind (run row12112Orientation.signs 32 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b8639063806365825182b3729362813292719071869064808173b2638063b37271327032907186907283726390638063706393628632907186907683b2637063653261326032)) = box12112_0_gram354_run0 := by decide +kernel

private def box12112_0_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram354_run0.bind (run row12112Orientation.signs 25 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b86390638063))).map Grid.toRows)
private def box12112_0_gram354_run32 : Option (Grid 12) := box12112_0_gram354_run32Rows.map Grid.ofRows
private theorem box12112_0_gram354_run32_eq : (box12112_0_gram354_run0.bind (run row12112Orientation.signs 25 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b86390638063)) = box12112_0_gram354_run32 := by decide +kernel

private theorem box12112_0_gram354_run : box12112_0_gram353_left.bind (run row12112Orientation.signs 57 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b8639063806365825182b3729362813292719071869064808173b2638063b37271327032907186907283726390638063706393628632907186907683b2637063653261326032) = box12112_0_gram354_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b8639063806365825182b3729362813292719071869064808173b2638063b37271327032907186907283726390638063706393628632907186907683b2637063653261326032 box12112_0_gram354_run0_eq (box12112_0_gram354_run32_eq)

def box12112_0_gram354 : Tree 12 := .close 57 0x72b1b271723171b6b1a5a194619476b376837183b563b26381636582b172916286906480b38753866194b873b8639063806365825182b3729362813292719071869064808173b2638063b37271327032907186907283726390638063706393628632907186907683b2637063653261326032
private theorem box12112_0_gram354_checked : box12112_0_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram353_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram354_run (by decide +kernel)

private def box12112_0_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram353_right.bind (run row12112Orientation.signs 32 0xa2b1b271a25151bab1a5a194b563b263b372b17291626532513253866194b263b372713286906480728372638063907186907683806370639071869076839183b263706393629062653261326032))).map Grid.toRows)
private def box12112_0_gram355_run0 : Option (Grid 12) := box12112_0_gram355_run0Rows.map Grid.ofRows
private theorem box12112_0_gram355_run0_eq : (box12112_0_gram353_right.bind (run row12112Orientation.signs 32 0xa2b1b271a25151bab1a5a194b563b263b372b17291626532513253866194b263b372713286906480728372638063907186907683806370639071869076839183b263706393629062653261326032)) = box12112_0_gram355_run0 := by decide +kernel

private def box12112_0_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram355_run0.bind (run row12112Orientation.signs 7 0xa2b1b271a25151bab1a5a194b563))).map Grid.toRows)
private def box12112_0_gram355_run32 : Option (Grid 12) := box12112_0_gram355_run32Rows.map Grid.ofRows
private theorem box12112_0_gram355_run32_eq : (box12112_0_gram355_run0.bind (run row12112Orientation.signs 7 0xa2b1b271a25151bab1a5a194b563)) = box12112_0_gram355_run32 := by decide +kernel

private theorem box12112_0_gram355_run : box12112_0_gram353_right.bind (run row12112Orientation.signs 39 0xa2b1b271a25151bab1a5a194b563b263b372b17291626532513253866194b263b372713286906480728372638063907186907683806370639071869076839183b263706393629062653261326032) = box12112_0_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa2b1b271a25151bab1a5a194b563b263b372b17291626532513253866194b263b372713286906480728372638063907186907683806370639071869076839183b263706393629062653261326032 box12112_0_gram355_run0_eq (box12112_0_gram355_run32_eq)

def box12112_0_gram355 : Tree 12 := .close 39 0xa2b1b271a25151bab1a5a194b563b263b372b17291626532513253866194b263b372713286906480728372638063907186907683806370639071869076839183b263706393629062653261326032
private theorem box12112_0_gram355_checked : box12112_0_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram355_run (by decide +kernel)

def box12112_0_gram353 : Tree 12 := .split 4 0x9071918392718132 3 6 (21621661145016) box12112_0_gram354 box12112_0_gram355
private theorem box12112_0_gram353_checked : box12112_0_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram353_run box12112_0_gram353_left_eq box12112_0_gram353_right_eq box12112_0_gram354_checked box12112_0_gram355_checked

private def box12112_0_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram352_right.bind (run row12112Orientation.signs 23 0xb273b263b321b387b1a5a194b873b863b563b2639182b3726532b13253869286b376b27676837283518286328132))).map Grid.toRows)
private def box12112_0_gram356_run0 : Option (Grid 12) := box12112_0_gram356_run0Rows.map Grid.ofRows
private theorem box12112_0_gram356_run0_eq : (box12112_0_gram352_right.bind (run row12112Orientation.signs 23 0xb273b263b321b387b1a5a194b873b863b563b2639182b3726532b13253869286b376b27676837283518286328132)) = box12112_0_gram356_run0 := by decide +kernel

private theorem box12112_0_gram356_run : box12112_0_gram352_right.bind (run row12112Orientation.signs 23 0xb273b263b321b387b1a5a194b873b863b563b2639182b3726532b13253869286b376b27676837283518286328132) = box12112_0_gram356_run0 :=
  box12112_0_gram356_run0_eq

def box12112_0_gram356 : Tree 12 := .close 23 0xb273b263b321b387b1a5a194b873b863b563b2639182b3726532b13253869286b376b27676837283518286328132
private theorem box12112_0_gram356_checked : box12112_0_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram356_run (by decide +kernel)

def box12112_0_gram352 : Tree 12 := .split 11 0x8690907190217063768391639362b162906261326032 2 8 (-84995899205687) box12112_0_gram353 box12112_0_gram356
private theorem box12112_0_gram352_checked : box12112_0_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram352_run box12112_0_gram352_left_eq box12112_0_gram352_right_eq box12112_0_gram353_checked box12112_0_gram356_checked

private def box12112_0_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram351_right.bind (run row12112Orientation.signs 12 0x8690907170639162b16076839163b0639362906261326032))).map Grid.toRows)
private def box12112_0_gram357_run0 : Option (Grid 12) := box12112_0_gram357_run0Rows.map Grid.ofRows
private theorem box12112_0_gram357_run0_eq : (box12112_0_gram351_right.bind (run row12112Orientation.signs 12 0x8690907170639162b16076839163b0639362906261326032)) = box12112_0_gram357_run0 := by decide +kernel

private theorem box12112_0_gram357_run : box12112_0_gram351_right.bind (run row12112Orientation.signs 12 0x8690907170639162b16076839163b0639362906261326032) = box12112_0_gram357_run0 :=
  box12112_0_gram357_run0_eq

private def box12112_0_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram357_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram357_left : Option (Grid 12) := box12112_0_gram357_leftRows.map Grid.ofRows
private theorem box12112_0_gram357_left_eq : splitChild? row12112Orientation.signs box12112_0_gram357_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram357_left := by decide +kernel

private def box12112_0_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram357_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram357_right : Option (Grid 12) := box12112_0_gram357_rightRows.map Grid.ofRows
private theorem box12112_0_gram357_right_eq : splitChild? row12112Orientation.signs box12112_0_gram357_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram357_right := by decide +kernel

private def box12112_0_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram357_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_0_gram358_run0 : Option (Grid 12) := box12112_0_gram358_run0Rows.map Grid.ofRows
private theorem box12112_0_gram358_run0_eq : (box12112_0_gram357_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_0_gram358_run0 := by decide +kernel

private theorem box12112_0_gram358_run : box12112_0_gram357_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_0_gram358_run0 :=
  box12112_0_gram358_run0_eq

private def box12112_0_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram358_run0 0 0 3 6 (45935119804611) false).map Grid.toRows)
private def box12112_0_gram358_left : Option (Grid 12) := box12112_0_gram358_leftRows.map Grid.ofRows
private theorem box12112_0_gram358_left_eq : splitChild? row12112Orientation.signs box12112_0_gram358_run0 0 0 3 6 (45935119804611) false = box12112_0_gram358_left := by decide +kernel

private def box12112_0_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram358_run0 0 0 3 6 (45935119804611) true).map Grid.toRows)
private def box12112_0_gram358_right : Option (Grid 12) := box12112_0_gram358_rightRows.map Grid.ofRows
private theorem box12112_0_gram358_right_eq : splitChild? row12112Orientation.signs box12112_0_gram358_run0 0 0 3 6 (45935119804611) true = box12112_0_gram358_right := by decide +kernel

private def box12112_0_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram358_left.bind (run row12112Orientation.signs 27 0x21a551a4a1b2a152a2b1a251b1a5a194b563b263b372b1729162713261947283b263726354616480b376768380638632653261326032))).map Grid.toRows)
private def box12112_0_gram359_run0 : Option (Grid 12) := box12112_0_gram359_run0Rows.map Grid.ofRows
private theorem box12112_0_gram359_run0_eq : (box12112_0_gram358_left.bind (run row12112Orientation.signs 27 0x21a551a4a1b2a152a2b1a251b1a5a194b563b263b372b1729162713261947283b263726354616480b376768380638632653261326032)) = box12112_0_gram359_run0 := by decide +kernel

private theorem box12112_0_gram359_run : box12112_0_gram358_left.bind (run row12112Orientation.signs 27 0x21a551a4a1b2a152a2b1a251b1a5a194b563b263b372b1729162713261947283b263726354616480b376768380638632653261326032) = box12112_0_gram359_run0 :=
  box12112_0_gram359_run0_eq

def box12112_0_gram359 : Tree 12 := .close 27 0x21a551a4a1b2a152a2b1a251b1a5a194b563b263b372b1729162713261947283b263726354616480b376768380638632653261326032
private theorem box12112_0_gram359_checked : box12112_0_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram359_run (by decide +kernel)

private def box12112_0_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram358_right.bind (run row12112Orientation.signs 10 0x6194643043214285439154619362916265326132))).map Grid.toRows)
private def box12112_0_gram360_run0 : Option (Grid 12) := box12112_0_gram360_run0Rows.map Grid.ofRows
private theorem box12112_0_gram360_run0_eq : (box12112_0_gram358_right.bind (run row12112Orientation.signs 10 0x6194643043214285439154619362916265326132)) = box12112_0_gram360_run0 := by decide +kernel

private theorem box12112_0_gram360_run : box12112_0_gram358_right.bind (run row12112Orientation.signs 10 0x6194643043214285439154619362916265326132) = box12112_0_gram360_run0 :=
  box12112_0_gram360_run0_eq

def box12112_0_gram360 : Tree 12 := .close 10 0x6194643043214285439154619362916265326132
private theorem box12112_0_gram360_checked : box12112_0_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram360_run (by decide +kernel)

def box12112_0_gram358 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (45935119804611) box12112_0_gram359 box12112_0_gram360
private theorem box12112_0_gram358_checked : box12112_0_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram358_run box12112_0_gram358_left_eq box12112_0_gram358_right_eq box12112_0_gram359_checked box12112_0_gram360_checked

private def box12112_0_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram357_right.bind (run row12112Orientation.signs 18 0x814284914281846142512130549695863286428561838263816365826182518286328132))).map Grid.toRows)
private def box12112_0_gram361_run0 : Option (Grid 12) := box12112_0_gram361_run0Rows.map Grid.ofRows
private theorem box12112_0_gram361_run0_eq : (box12112_0_gram357_right.bind (run row12112Orientation.signs 18 0x814284914281846142512130549695863286428561838263816365826182518286328132)) = box12112_0_gram361_run0 := by decide +kernel

private theorem box12112_0_gram361_run : box12112_0_gram357_right.bind (run row12112Orientation.signs 18 0x814284914281846142512130549695863286428561838263816365826182518286328132) = box12112_0_gram361_run0 :=
  box12112_0_gram361_run0_eq

def box12112_0_gram361 : Tree 12 := .close 18 0x814284914281846142512130549695863286428561838263816365826182518286328132
private theorem box12112_0_gram361_checked : box12112_0_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram361_run (by decide +kernel)

def box12112_0_gram357 : Tree 12 := .split 12 0x8690907170639162b16076839163b0639362906261326032 2 8 (-84995899205687) box12112_0_gram358 box12112_0_gram361
private theorem box12112_0_gram357_checked : box12112_0_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram357_run box12112_0_gram357_left_eq box12112_0_gram357_right_eq box12112_0_gram358_checked box12112_0_gram361_checked

def box12112_0_gram351 : Tree 12 := .split 2 0x92717283 3 6 (33778390474814) box12112_0_gram352 box12112_0_gram357
private theorem box12112_0_gram351_checked : box12112_0_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram351_run box12112_0_gram351_left_eq box12112_0_gram351_right_eq box12112_0_gram352_checked box12112_0_gram357_checked

private def box12112_0_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram350_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_0_gram362_run0 : Option (Grid 12) := box12112_0_gram362_run0Rows.map Grid.ofRows
private theorem box12112_0_gram362_run0_eq : (box12112_0_gram350_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_0_gram362_run0 := by decide +kernel

private theorem box12112_0_gram362_run : box12112_0_gram350_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_0_gram362_run0 :=
  box12112_0_gram362_run0_eq

def box12112_0_gram362 : Tree 12 := .close 2 0x86528632
private theorem box12112_0_gram362_checked : box12112_0_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram362_run (by decide +kernel)

def box12112_0_gram350 : Tree 12 := .split 0 0x0 2 8 (-61200558828428) box12112_0_gram351 box12112_0_gram362
private theorem box12112_0_gram350_checked : box12112_0_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram350_run box12112_0_gram350_left_eq box12112_0_gram350_right_eq box12112_0_gram351_checked box12112_0_gram362_checked

private def box12112_0_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram349_right.bind (run row12112Orientation.signs 13 0xa194916291709021906292718265726370638652653261326032))).map Grid.toRows)
private def box12112_0_gram363_run0 : Option (Grid 12) := box12112_0_gram363_run0Rows.map Grid.ofRows
private theorem box12112_0_gram363_run0_eq : (box12112_0_gram349_right.bind (run row12112Orientation.signs 13 0xa194916291709021906292718265726370638652653261326032)) = box12112_0_gram363_run0 := by decide +kernel

private theorem box12112_0_gram363_run : box12112_0_gram349_right.bind (run row12112Orientation.signs 13 0xa194916291709021906292718265726370638652653261326032) = box12112_0_gram363_run0 :=
  box12112_0_gram363_run0_eq

private def box12112_0_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram363_run0 0 0 2 8 (-73696242984779) false).map Grid.toRows)
private def box12112_0_gram363_left : Option (Grid 12) := box12112_0_gram363_leftRows.map Grid.ofRows
private theorem box12112_0_gram363_left_eq : splitChild? row12112Orientation.signs box12112_0_gram363_run0 0 0 2 8 (-73696242984779) false = box12112_0_gram363_left := by decide +kernel

private def box12112_0_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram363_run0 0 0 2 8 (-73696242984779) true).map Grid.toRows)
private def box12112_0_gram363_right : Option (Grid 12) := box12112_0_gram363_rightRows.map Grid.ofRows
private theorem box12112_0_gram363_right_eq : splitChild? row12112Orientation.signs box12112_0_gram363_run0 0 0 2 8 (-73696242984779) true = box12112_0_gram363_right := by decide +kernel

private def box12112_0_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram363_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_0_gram364_run0 : Option (Grid 12) := box12112_0_gram364_run0Rows.map Grid.ofRows
private theorem box12112_0_gram364_run0_eq : (box12112_0_gram363_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_0_gram364_run0 := by decide +kernel

private theorem box12112_0_gram364_run : box12112_0_gram363_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_0_gram364_run0 :=
  box12112_0_gram364_run0_eq

private def box12112_0_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram364_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram364_left : Option (Grid 12) := box12112_0_gram364_leftRows.map Grid.ofRows
private theorem box12112_0_gram364_left_eq : splitChild? row12112Orientation.signs box12112_0_gram364_run0 0 0 3 6 (82405307794004) false = box12112_0_gram364_left := by decide +kernel

private def box12112_0_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram364_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram364_right : Option (Grid 12) := box12112_0_gram364_rightRows.map Grid.ofRows
private theorem box12112_0_gram364_right_eq : splitChild? row12112Orientation.signs box12112_0_gram364_run0 0 0 3 6 (82405307794004) true = box12112_0_gram364_right := by decide +kernel

private def box12112_0_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram364_left.bind (run row12112Orientation.signs 12 0x619464304031432142964391648093628652653261326032))).map Grid.toRows)
private def box12112_0_gram365_run0 : Option (Grid 12) := box12112_0_gram365_run0Rows.map Grid.ofRows
private theorem box12112_0_gram365_run0_eq : (box12112_0_gram364_left.bind (run row12112Orientation.signs 12 0x619464304031432142964391648093628652653261326032)) = box12112_0_gram365_run0 := by decide +kernel

private theorem box12112_0_gram365_run : box12112_0_gram364_left.bind (run row12112Orientation.signs 12 0x619464304031432142964391648093628652653261326032) = box12112_0_gram365_run0 :=
  box12112_0_gram365_run0_eq

def box12112_0_gram365 : Tree 12 := .close 12 0x619464304031432142964391648093628652653261326032
private theorem box12112_0_gram365_checked : box12112_0_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram365_run (by decide +kernel)

private def box12112_0_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram364_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a5b172b43264324321423042104296b563b263b372403143216480b26372634253b372849143917280b120728576837563b2637263b0637063936291628162865265326132))).map Grid.toRows)
private def box12112_0_gram366_run0 : Option (Grid 12) := box12112_0_gram366_run0Rows.map Grid.ofRows
private theorem box12112_0_gram366_run0_eq : (box12112_0_gram364_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a5b172b43264324321423042104296b563b263b372403143216480b26372634253b372849143917280b120728576837563b2637263b0637063936291628162865265326132)) = box12112_0_gram366_run0 := by decide +kernel

private def box12112_0_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram366_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a5b172b432))).map Grid.toRows)
private def box12112_0_gram366_run32 : Option (Grid 12) := box12112_0_gram366_run32Rows.map Grid.ofRows
private theorem box12112_0_gram366_run32_eq : (box12112_0_gram366_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a5b172b432)) = box12112_0_gram366_run32 := by decide +kernel

private theorem box12112_0_gram366_run : box12112_0_gram364_right.bind (run row12112Orientation.signs 38 0xb241b4214296b1a5b172b43264324321423042104296b563b263b372403143216480b26372634253b372849143917280b120728576837563b2637263b0637063936291628162865265326132) = box12112_0_gram366_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb241b4214296b1a5b172b43264324321423042104296b563b263b372403143216480b26372634253b372849143917280b120728576837563b2637263b0637063936291628162865265326132 box12112_0_gram366_run0_eq (box12112_0_gram366_run32_eq)

def box12112_0_gram366 : Tree 12 := .close 38 0xb241b4214296b1a5b172b43264324321423042104296b563b263b372403143216480b26372634253b372849143917280b120728576837563b2637263b0637063936291628162865265326132
private theorem box12112_0_gram366_checked : box12112_0_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram366_run (by decide +kernel)

def box12112_0_gram364 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (82405307794004) box12112_0_gram365 box12112_0_gram366
private theorem box12112_0_gram364_checked : box12112_0_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram364_run box12112_0_gram364_left_eq box12112_0_gram364_right_eq box12112_0_gram365_checked box12112_0_gram366_checked

private def box12112_0_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram363_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_0_gram367_run0 : Option (Grid 12) := box12112_0_gram367_run0Rows.map Grid.ofRows
private theorem box12112_0_gram367_run0_eq : (box12112_0_gram363_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_0_gram367_run0 := by decide +kernel

private theorem box12112_0_gram367_run : box12112_0_gram363_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_0_gram367_run0 :=
  box12112_0_gram367_run0_eq

def box12112_0_gram367 : Tree 12 := .close 2 0x86328620
private theorem box12112_0_gram367_checked : box12112_0_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram367_run (by decide +kernel)

def box12112_0_gram363 : Tree 12 := .split 13 0xa194916291709021906292718265726370638652653261326032 2 8 (-73696242984779) box12112_0_gram364 box12112_0_gram367
private theorem box12112_0_gram363_checked : box12112_0_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram363_run box12112_0_gram363_left_eq box12112_0_gram363_right_eq box12112_0_gram364_checked box12112_0_gram367_checked

def box12112_0_gram349 : Tree 12 := .split 18 0x865251323210213032105162653261322130321021303210213061203210603272302130 3 6 (58091849134409) box12112_0_gram350 box12112_0_gram363
private theorem box12112_0_gram349_checked : box12112_0_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram349_run box12112_0_gram349_left_eq box12112_0_gram349_right_eq box12112_0_gram350_checked box12112_0_gram363_checked

def box12112_0_gram321 : Tree 12 := .split 0 0x0 2 3 (80807705409799) box12112_0_gram322 box12112_0_gram349
theorem box12112_0_gram321_checked : box12112_0_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram321_run box12112_0_gram321_left_eq box12112_0_gram321_right_eq box12112_0_gram322_checked box12112_0_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
