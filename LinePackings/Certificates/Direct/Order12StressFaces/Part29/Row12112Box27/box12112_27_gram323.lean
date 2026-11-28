module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram209_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_27_gram323_run0 : Option (Grid 12) := box12112_27_gram323_run0Rows.map Grid.ofRows
private theorem box12112_27_gram323_run0_eq : (box12112_27_gram209_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_27_gram323_run0 := by decide +kernel

private theorem box12112_27_gram323_run : box12112_27_gram209_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_27_gram323_run0 :=
  box12112_27_gram323_run0_eq

private def box12112_27_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram323_run0 0 0 3 6 (-3022811876381) false).map Grid.toRows)
private def box12112_27_gram323_left : Option (Grid 12) := box12112_27_gram323_leftRows.map Grid.ofRows
private theorem box12112_27_gram323_left_eq : splitChild? row12112Orientation.signs box12112_27_gram323_run0 0 0 3 6 (-3022811876381) false = box12112_27_gram323_left := by decide +kernel

private def box12112_27_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram323_run0 0 0 3 6 (-3022811876381) true).map Grid.toRows)
private def box12112_27_gram323_right : Option (Grid 12) := box12112_27_gram323_rightRows.map Grid.ofRows
private theorem box12112_27_gram323_right_eq : splitChild? row12112Orientation.signs box12112_27_gram323_run0 0 0 3 6 (-3022811876381) true = box12112_27_gram323_right := by decide +kernel

private def box12112_27_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram323_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132))).map Grid.toRows)
private def box12112_27_gram324_run0 : Option (Grid 12) := box12112_27_gram324_run0Rows.map Grid.ofRows
private theorem box12112_27_gram324_run0_eq : (box12112_27_gram323_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132)) = box12112_27_gram324_run0 := by decide +kernel

private theorem box12112_27_gram324_run : box12112_27_gram323_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132) = box12112_27_gram324_run0 :=
  box12112_27_gram324_run0_eq

private def box12112_27_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram324_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram324_left : Option (Grid 12) := box12112_27_gram324_leftRows.map Grid.ofRows
private theorem box12112_27_gram324_left_eq : splitChild? row12112Orientation.signs box12112_27_gram324_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram324_left := by decide +kernel

private def box12112_27_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram324_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram324_right : Option (Grid 12) := box12112_27_gram324_rightRows.map Grid.ofRows
private theorem box12112_27_gram324_right_eq : splitChild? row12112Orientation.signs box12112_27_gram324_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram324_right := by decide +kernel

private def box12112_27_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram324_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132))).map Grid.toRows)
private def box12112_27_gram325_run0 : Option (Grid 12) := box12112_27_gram325_run0Rows.map Grid.ofRows
private theorem box12112_27_gram325_run0_eq : (box12112_27_gram324_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132)) = box12112_27_gram325_run0 := by decide +kernel

private theorem box12112_27_gram325_run : box12112_27_gram324_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132) = box12112_27_gram325_run0 :=
  box12112_27_gram325_run0_eq

def box12112_27_gram325 : Tree 12 := .close 8 0x80328296928692717283918386328132
private theorem box12112_27_gram325_checked : box12112_27_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram325_run (by decide +kernel)

private theorem box12112_27_gram326_run : box12112_27_gram324_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram324_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram324_right

private def box12112_27_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram324_right 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram326_left : Option (Grid 12) := box12112_27_gram326_leftRows.map Grid.ofRows
private theorem box12112_27_gram326_left_eq : splitChild? row12112Orientation.signs box12112_27_gram324_right 0 0 2 3 (65374326170382) false = box12112_27_gram326_left := by decide +kernel

private def box12112_27_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram324_right 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram326_right : Option (Grid 12) := box12112_27_gram326_rightRows.map Grid.ofRows
private theorem box12112_27_gram326_right_eq : splitChild? row12112Orientation.signs box12112_27_gram324_right 0 0 2 3 (65374326170382) true = box12112_27_gram326_right := by decide +kernel

private def box12112_27_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram326_left.bind (run row12112Orientation.signs 6 0x728592717521728351322130))).map Grid.toRows)
private def box12112_27_gram327_run0 : Option (Grid 12) := box12112_27_gram327_run0Rows.map Grid.ofRows
private theorem box12112_27_gram327_run0_eq : (box12112_27_gram326_left.bind (run row12112Orientation.signs 6 0x728592717521728351322130)) = box12112_27_gram327_run0 := by decide +kernel

private theorem box12112_27_gram327_run : box12112_27_gram326_left.bind (run row12112Orientation.signs 6 0x728592717521728351322130) = box12112_27_gram327_run0 :=
  box12112_27_gram327_run0_eq

private def box12112_27_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram327_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram327_left : Option (Grid 12) := box12112_27_gram327_leftRows.map Grid.ofRows
private theorem box12112_27_gram327_left_eq : splitChild? row12112Orientation.signs box12112_27_gram327_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram327_left := by decide +kernel

private def box12112_27_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram327_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram327_right : Option (Grid 12) := box12112_27_gram327_rightRows.map Grid.ofRows
private theorem box12112_27_gram327_right_eq : splitChild? row12112Orientation.signs box12112_27_gram327_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram327_right := by decide +kernel

private def box12112_27_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram327_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_27_gram328_run0 : Option (Grid 12) := box12112_27_gram328_run0Rows.map Grid.ofRows
private theorem box12112_27_gram328_run0_eq : (box12112_27_gram327_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_27_gram328_run0 := by decide +kernel

private theorem box12112_27_gram328_run : box12112_27_gram327_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_27_gram328_run0 :=
  box12112_27_gram328_run0_eq

private def box12112_27_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram328_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram328_left : Option (Grid 12) := box12112_27_gram328_leftRows.map Grid.ofRows
private theorem box12112_27_gram328_left_eq : splitChild? row12112Orientation.signs box12112_27_gram328_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram328_left := by decide +kernel

private def box12112_27_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram328_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram328_right : Option (Grid 12) := box12112_27_gram328_rightRows.map Grid.ofRows
private theorem box12112_27_gram328_right_eq : splitChild? row12112Orientation.signs box12112_27_gram328_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram328_right := by decide +kernel

private def box12112_27_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram328_left.bind (run row12112Orientation.signs 15 0x632161988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram329_run0 : Option (Grid 12) := box12112_27_gram329_run0Rows.map Grid.ofRows
private theorem box12112_27_gram329_run0_eq : (box12112_27_gram328_left.bind (run row12112Orientation.signs 15 0x632161988196819391838692936292719286728391837183815286328132)) = box12112_27_gram329_run0 := by decide +kernel

private theorem box12112_27_gram329_run : box12112_27_gram328_left.bind (run row12112Orientation.signs 15 0x632161988196819391838692936292719286728391837183815286328132) = box12112_27_gram329_run0 :=
  box12112_27_gram329_run0_eq

def box12112_27_gram329 : Tree 12 := .close 15 0x632161988196819391838692936292719286728391837183815286328132
private theorem box12112_27_gram329_checked : box12112_27_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram329_run (by decide +kernel)

private def box12112_27_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram328_right.bind (run row12112Orientation.signs 32 0x6194648040814031869084914391907191838063936292719286869091839362906281329271907192869183816380639362906286328673763271327032927172838132))).map Grid.toRows)
private def box12112_27_gram330_run0 : Option (Grid 12) := box12112_27_gram330_run0Rows.map Grid.ofRows
private theorem box12112_27_gram330_run0_eq : (box12112_27_gram328_right.bind (run row12112Orientation.signs 32 0x6194648040814031869084914391907191838063936292719286869091839362906281329271907192869183816380639362906286328673763271327032927172838132)) = box12112_27_gram330_run0 := by decide +kernel

private def box12112_27_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram330_run0.bind (run row12112Orientation.signs 2 0x61946480))).map Grid.toRows)
private def box12112_27_gram330_run32 : Option (Grid 12) := box12112_27_gram330_run32Rows.map Grid.ofRows
private theorem box12112_27_gram330_run32_eq : (box12112_27_gram330_run0.bind (run row12112Orientation.signs 2 0x61946480)) = box12112_27_gram330_run32 := by decide +kernel

private theorem box12112_27_gram330_run : box12112_27_gram328_right.bind (run row12112Orientation.signs 34 0x6194648040814031869084914391907191838063936292719286869091839362906281329271907192869183816380639362906286328673763271327032927172838132) = box12112_27_gram330_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6194648040814031869084914391907191838063936292719286869091839362906281329271907192869183816380639362906286328673763271327032927172838132 box12112_27_gram330_run0_eq (box12112_27_gram330_run32_eq)

def box12112_27_gram330 : Tree 12 := .close 34 0x6194648040814031869084914391907191838063936292719286869091839362906281329271907192869183816380639362906286328673763271327032927172838132
private theorem box12112_27_gram330_checked : box12112_27_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram330_run (by decide +kernel)

def box12112_27_gram328 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-129890654105475) box12112_27_gram329 box12112_27_gram330
private theorem box12112_27_gram328_checked : box12112_27_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram328_run box12112_27_gram328_left_eq box12112_27_gram328_right_eq box12112_27_gram329_checked box12112_27_gram330_checked

private def box12112_27_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram327_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram331_run0 : Option (Grid 12) := box12112_27_gram331_run0Rows.map Grid.ofRows
private theorem box12112_27_gram331_run0_eq : (box12112_27_gram327_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram331_run0 := by decide +kernel

private theorem box12112_27_gram331_run : box12112_27_gram327_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram331_run0 :=
  box12112_27_gram331_run0_eq

private def box12112_27_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram331_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram331_left : Option (Grid 12) := box12112_27_gram331_leftRows.map Grid.ofRows
private theorem box12112_27_gram331_left_eq : splitChild? row12112Orientation.signs box12112_27_gram331_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram331_left := by decide +kernel

private def box12112_27_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram331_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram331_right : Option (Grid 12) := box12112_27_gram331_rightRows.map Grid.ofRows
private theorem box12112_27_gram331_right_eq : splitChild? row12112Orientation.signs box12112_27_gram331_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram331_right := by decide +kernel

private def box12112_27_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram331_left.bind (run row12112Orientation.signs 20 0x90714031713243917285918393629062703292717521928672857683728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram332_run0 : Option (Grid 12) := box12112_27_gram332_run0Rows.map Grid.ofRows
private theorem box12112_27_gram332_run0_eq : (box12112_27_gram331_left.bind (run row12112Orientation.signs 20 0x90714031713243917285918393629062703292717521928672857683728391837183815286328132)) = box12112_27_gram332_run0 := by decide +kernel

private theorem box12112_27_gram332_run : box12112_27_gram331_left.bind (run row12112Orientation.signs 20 0x90714031713243917285918393629062703292717521928672857683728391837183815286328132) = box12112_27_gram332_run0 :=
  box12112_27_gram332_run0_eq

private def box12112_27_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram332_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram332_left : Option (Grid 12) := box12112_27_gram332_leftRows.map Grid.ofRows
private theorem box12112_27_gram332_left_eq : splitChild? row12112Orientation.signs box12112_27_gram332_run0 0 0 2 3 (59183619265019) false = box12112_27_gram332_left := by decide +kernel

private def box12112_27_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram332_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram332_right : Option (Grid 12) := box12112_27_gram332_rightRows.map Grid.ofRows
private theorem box12112_27_gram332_right_eq : splitChild? row12112Orientation.signs box12112_27_gram332_run0 0 0 2 3 (59183619265019) true = box12112_27_gram332_right := by decide +kernel

private def box12112_27_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram332_left.bind (run row12112Orientation.signs 25 0x8641869084906198819690868063849190718690918370639362906286528152863265328132713261325132603292712130))).map Grid.toRows)
private def box12112_27_gram333_run0 : Option (Grid 12) := box12112_27_gram333_run0Rows.map Grid.ofRows
private theorem box12112_27_gram333_run0_eq : (box12112_27_gram332_left.bind (run row12112Orientation.signs 25 0x8641869084906198819690868063849190718690918370639362906286528152863265328132713261325132603292712130)) = box12112_27_gram333_run0 := by decide +kernel

private theorem box12112_27_gram333_run : box12112_27_gram332_left.bind (run row12112Orientation.signs 25 0x8641869084906198819690868063849190718690918370639362906286528152863265328132713261325132603292712130) = box12112_27_gram333_run0 :=
  box12112_27_gram333_run0_eq

def box12112_27_gram333 : Tree 12 := .close 25 0x8641869084906198819690868063849190718690918370639362906286528152863265328132713261325132603292712130
private theorem box12112_27_gram333_checked : box12112_27_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram333_run (by decide +kernel)

private def box12112_27_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram332_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_27_gram334_run0 : Option (Grid 12) := box12112_27_gram334_run0Rows.map Grid.ofRows
private theorem box12112_27_gram334_run0_eq : (box12112_27_gram332_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_27_gram334_run0 := by decide +kernel

private theorem box12112_27_gram334_run : box12112_27_gram332_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_27_gram334_run0 :=
  box12112_27_gram334_run0_eq

def box12112_27_gram334 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_27_gram334_checked : box12112_27_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram334_run (by decide +kernel)

def box12112_27_gram332 : Tree 12 := .split 20 0x90714031713243917285918393629062703292717521928672857683728391837183815286328132 2 3 (59183619265019) box12112_27_gram333 box12112_27_gram334
private theorem box12112_27_gram332_checked : box12112_27_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram332_run box12112_27_gram332_left_eq box12112_27_gram332_right_eq box12112_27_gram333_checked box12112_27_gram334_checked

private def box12112_27_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram331_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729286b263b3728632b276b165867381737632713272835382))).map Grid.toRows)
private def box12112_27_gram335_run0 : Option (Grid 12) := box12112_27_gram335_run0Rows.map Grid.ofRows
private theorem box12112_27_gram335_run0_eq : (box12112_27_gram331_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729286b263b3728632b276b165867381737632713272835382)) = box12112_27_gram335_run0 := by decide +kernel

private theorem box12112_27_gram335_run : box12112_27_gram331_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b3729286b263b3728632b276b165867381737632713272835382) = box12112_27_gram335_run0 :=
  box12112_27_gram335_run0_eq

private def box12112_27_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram335_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram335_left : Option (Grid 12) := box12112_27_gram335_leftRows.map Grid.ofRows
private theorem box12112_27_gram335_left_eq : splitChild? row12112Orientation.signs box12112_27_gram335_run0 0 0 2 3 (59183619265019) false = box12112_27_gram335_left := by decide +kernel

private def box12112_27_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram335_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram335_right : Option (Grid 12) := box12112_27_gram335_rightRows.map Grid.ofRows
private theorem box12112_27_gram335_right_eq : splitChild? row12112Orientation.signs box12112_27_gram335_run0 0 0 2 3 (59183619265019) true = box12112_27_gram335_right := by decide +kernel

private def box12112_27_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram335_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372936286326532b132813251322130))).map Grid.toRows)
private def box12112_27_gram336_run0 : Option (Grid 12) := box12112_27_gram336_run0Rows.map Grid.ofRows
private theorem box12112_27_gram336_run0_eq : (box12112_27_gram335_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372936286326532b132813251322130)) = box12112_27_gram336_run0 := by decide +kernel

private theorem box12112_27_gram336_run : box12112_27_gram335_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b563658253825182b372936286326532b132813251322130) = box12112_27_gram336_run0 :=
  box12112_27_gram336_run0_eq

def box12112_27_gram336 : Tree 12 := .close 15 0xb1a5a1949183b563658253825182b372936286326532b132813251322130
private theorem box12112_27_gram336_checked : box12112_27_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram335_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram336_run (by decide +kernel)

private def box12112_27_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram335_right.bind (run row12112Orientation.signs 18 0xb1a2a152a2b1a25151bab1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram337_run0 : Option (Grid 12) := box12112_27_gram337_run0Rows.map Grid.ofRows
private theorem box12112_27_gram337_run0_eq : (box12112_27_gram335_right.bind (run row12112Orientation.signs 18 0xb1a2a152a2b1a25151bab1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_27_gram337_run0 := by decide +kernel

private theorem box12112_27_gram337_run : box12112_27_gram335_right.bind (run row12112Orientation.signs 18 0xb1a2a152a2b1a25151bab1a5a1949183b56353825182b37293626532b132813251322130) = box12112_27_gram337_run0 :=
  box12112_27_gram337_run0_eq

def box12112_27_gram337 : Tree 12 := .close 18 0xb1a2a152a2b1a25151bab1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_27_gram337_checked : box12112_27_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram335_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram337_run (by decide +kernel)

def box12112_27_gram335 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b3729286b263b3728632b276b165867381737632713272835382 2 3 (59183619265019) box12112_27_gram336 box12112_27_gram337
private theorem box12112_27_gram335_checked : box12112_27_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram335_run box12112_27_gram335_left_eq box12112_27_gram335_right_eq box12112_27_gram336_checked box12112_27_gram337_checked

def box12112_27_gram331 : Tree 12 := .split 1 0x8673 2 8 (-129890654105475) box12112_27_gram332 box12112_27_gram335
private theorem box12112_27_gram331_checked : box12112_27_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram331_run box12112_27_gram331_left_eq box12112_27_gram331_right_eq box12112_27_gram332_checked box12112_27_gram335_checked

def box12112_27_gram327 : Tree 12 := .split 6 0x728592717521728351322130 3 6 (-14799633971490) box12112_27_gram328 box12112_27_gram331
private theorem box12112_27_gram327_checked : box12112_27_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram326_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram327_run box12112_27_gram327_left_eq box12112_27_gram327_right_eq box12112_27_gram328_checked box12112_27_gram331_checked

private def box12112_27_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram326_right.bind (run row12112Orientation.signs 11 0x92717285763275217283918372638632813251322130))).map Grid.toRows)
private def box12112_27_gram338_run0 : Option (Grid 12) := box12112_27_gram338_run0Rows.map Grid.ofRows
private theorem box12112_27_gram338_run0_eq : (box12112_27_gram326_right.bind (run row12112Orientation.signs 11 0x92717285763275217283918372638632813251322130)) = box12112_27_gram338_run0 := by decide +kernel

private theorem box12112_27_gram338_run : box12112_27_gram326_right.bind (run row12112Orientation.signs 11 0x92717285763275217283918372638632813251322130) = box12112_27_gram338_run0 :=
  box12112_27_gram338_run0_eq

private def box12112_27_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram338_run0 0 0 3 6 (-14799633971490) false).map Grid.toRows)
private def box12112_27_gram338_left : Option (Grid 12) := box12112_27_gram338_leftRows.map Grid.ofRows
private theorem box12112_27_gram338_left_eq : splitChild? row12112Orientation.signs box12112_27_gram338_run0 0 0 3 6 (-14799633971490) false = box12112_27_gram338_left := by decide +kernel

private def box12112_27_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram338_run0 0 0 3 6 (-14799633971490) true).map Grid.toRows)
private def box12112_27_gram338_right : Option (Grid 12) := box12112_27_gram338_rightRows.map Grid.ofRows
private theorem box12112_27_gram338_right_eq : splitChild? row12112Orientation.signs box12112_27_gram338_run0 0 0 3 6 (-14799633971490) true = box12112_27_gram338_right := by decide +kernel

private def box12112_27_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram338_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_27_gram339_run0 : Option (Grid 12) := box12112_27_gram339_run0Rows.map Grid.ofRows
private theorem box12112_27_gram339_run0_eq : (box12112_27_gram338_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_27_gram339_run0 := by decide +kernel

private theorem box12112_27_gram339_run : box12112_27_gram338_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_27_gram339_run0 :=
  box12112_27_gram339_run0_eq

def box12112_27_gram339 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_27_gram339_checked : box12112_27_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram339_run (by decide +kernel)

private def box12112_27_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram338_right.bind (run row12112Orientation.signs 27 0x819691838163863281328690619882969286816380639271907190318690918393629062907190319286918386737063936261326032))).map Grid.toRows)
private def box12112_27_gram340_run0 : Option (Grid 12) := box12112_27_gram340_run0Rows.map Grid.ofRows
private theorem box12112_27_gram340_run0_eq : (box12112_27_gram338_right.bind (run row12112Orientation.signs 27 0x819691838163863281328690619882969286816380639271907190318690918393629062907190319286918386737063936261326032)) = box12112_27_gram340_run0 := by decide +kernel

private theorem box12112_27_gram340_run : box12112_27_gram338_right.bind (run row12112Orientation.signs 27 0x819691838163863281328690619882969286816380639271907190318690918393629062907190319286918386737063936261326032) = box12112_27_gram340_run0 :=
  box12112_27_gram340_run0_eq

def box12112_27_gram340 : Tree 12 := .close 27 0x819691838163863281328690619882969286816380639271907190318690918393629062907190319286918386737063936261326032
private theorem box12112_27_gram340_checked : box12112_27_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram340_run (by decide +kernel)

def box12112_27_gram338 : Tree 12 := .split 11 0x92717285763275217283918372638632813251322130 3 6 (-14799633971490) box12112_27_gram339 box12112_27_gram340
private theorem box12112_27_gram338_checked : box12112_27_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram326_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram338_run box12112_27_gram338_left_eq box12112_27_gram338_right_eq box12112_27_gram339_checked box12112_27_gram340_checked

def box12112_27_gram326 : Tree 12 := .split 0 0x0 2 3 (65374326170382) box12112_27_gram327 box12112_27_gram338
private theorem box12112_27_gram326_checked : box12112_27_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram326_run box12112_27_gram326_left_eq box12112_27_gram326_right_eq box12112_27_gram327_checked box12112_27_gram338_checked

def box12112_27_gram324 : Tree 12 := .split 7 0x9362927186737263516265326132 2 8 (-141186272924060) box12112_27_gram325 box12112_27_gram326
private theorem box12112_27_gram324_checked : box12112_27_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram324_run box12112_27_gram324_left_eq box12112_27_gram324_right_eq box12112_27_gram325_checked box12112_27_gram326_checked

private def box12112_27_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram323_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032))).map Grid.toRows)
private def box12112_27_gram341_run0 : Option (Grid 12) := box12112_27_gram341_run0Rows.map Grid.ofRows
private theorem box12112_27_gram341_run0_eq : (box12112_27_gram323_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032)) = box12112_27_gram341_run0 := by decide +kernel

private theorem box12112_27_gram341_run : box12112_27_gram323_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032) = box12112_27_gram341_run0 :=
  box12112_27_gram341_run0_eq

private def box12112_27_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram341_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram341_left : Option (Grid 12) := box12112_27_gram341_leftRows.map Grid.ofRows
private theorem box12112_27_gram341_left_eq : splitChild? row12112Orientation.signs box12112_27_gram341_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram341_left := by decide +kernel

private def box12112_27_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram341_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram341_right : Option (Grid 12) := box12112_27_gram341_rightRows.map Grid.ofRows
private theorem box12112_27_gram341_right_eq : splitChild? row12112Orientation.signs box12112_27_gram341_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram341_right := by decide +kernel

private def box12112_27_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram341_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132))).map Grid.toRows)
private def box12112_27_gram342_run0 : Option (Grid 12) := box12112_27_gram342_run0Rows.map Grid.ofRows
private theorem box12112_27_gram342_run0_eq : (box12112_27_gram341_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132)) = box12112_27_gram342_run0 := by decide +kernel

private theorem box12112_27_gram342_run : box12112_27_gram341_left.bind (run row12112Orientation.signs 9 0x728591839362927175219286728386328132) = box12112_27_gram342_run0 :=
  box12112_27_gram342_run0_eq

private def box12112_27_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram342_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram342_left : Option (Grid 12) := box12112_27_gram342_leftRows.map Grid.ofRows
private theorem box12112_27_gram342_left_eq : splitChild? row12112Orientation.signs box12112_27_gram342_run0 0 0 2 3 (65374326170382) false = box12112_27_gram342_left := by decide +kernel

private def box12112_27_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram342_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram342_right : Option (Grid 12) := box12112_27_gram342_rightRows.map Grid.ofRows
private theorem box12112_27_gram342_right_eq : splitChild? row12112Orientation.signs box12112_27_gram342_run0 0 0 2 3 (65374326170382) true = box12112_27_gram342_right := by decide +kernel

private def box12112_27_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram342_left.bind (run row12112Orientation.signs 32 0x8196619464818690648090719031403186909183936270328491439192719071903172857283918371839362815280527532813261325132703260325032927175212130))).map Grid.toRows)
private def box12112_27_gram343_run0 : Option (Grid 12) := box12112_27_gram343_run0Rows.map Grid.ofRows
private theorem box12112_27_gram343_run0_eq : (box12112_27_gram342_left.bind (run row12112Orientation.signs 32 0x8196619464818690648090719031403186909183936270328491439192719071903172857283918371839362815280527532813261325132703260325032927175212130)) = box12112_27_gram343_run0 := by decide +kernel

private def box12112_27_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram343_run0.bind (run row12112Orientation.signs 2 0x81966194))).map Grid.toRows)
private def box12112_27_gram343_run32 : Option (Grid 12) := box12112_27_gram343_run32Rows.map Grid.ofRows
private theorem box12112_27_gram343_run32_eq : (box12112_27_gram343_run0.bind (run row12112Orientation.signs 2 0x81966194)) = box12112_27_gram343_run32 := by decide +kernel

private theorem box12112_27_gram343_run : box12112_27_gram342_left.bind (run row12112Orientation.signs 34 0x8196619464818690648090719031403186909183936270328491439192719071903172857283918371839362815280527532813261325132703260325032927175212130) = box12112_27_gram343_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8196619464818690648090719031403186909183936270328491439192719071903172857283918371839362815280527532813261325132703260325032927175212130 box12112_27_gram343_run0_eq (box12112_27_gram343_run32_eq)

def box12112_27_gram343 : Tree 12 := .close 34 0x8196619464818690648090719031403186909183936270328491439192719071903172857283918371839362815280527532813261325132703260325032927175212130
private theorem box12112_27_gram343_checked : box12112_27_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram343_run (by decide +kernel)

private def box12112_27_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram342_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram344_run0 : Option (Grid 12) := box12112_27_gram344_run0Rows.map Grid.ofRows
private theorem box12112_27_gram344_run0_eq : (box12112_27_gram342_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram344_run0 := by decide +kernel

private theorem box12112_27_gram344_run : box12112_27_gram342_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram344_run0 :=
  box12112_27_gram344_run0_eq

def box12112_27_gram344 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram344_checked : box12112_27_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram344_run (by decide +kernel)

def box12112_27_gram342 : Tree 12 := .split 9 0x728591839362927175219286728386328132 2 3 (65374326170382) box12112_27_gram343 box12112_27_gram344
private theorem box12112_27_gram342_checked : box12112_27_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram341_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram342_run box12112_27_gram342_left_eq box12112_27_gram342_right_eq box12112_27_gram343_checked box12112_27_gram344_checked

private theorem box12112_27_gram345_run : box12112_27_gram341_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram341_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram341_right

private def box12112_27_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram341_right 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram345_left : Option (Grid 12) := box12112_27_gram345_leftRows.map Grid.ofRows
private theorem box12112_27_gram345_left_eq : splitChild? row12112Orientation.signs box12112_27_gram341_right 0 0 2 3 (65374326170382) false = box12112_27_gram345_left := by decide +kernel

private def box12112_27_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram341_right 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram345_right : Option (Grid 12) := box12112_27_gram345_rightRows.map Grid.ofRows
private theorem box12112_27_gram345_right_eq : splitChild? row12112Orientation.signs box12112_27_gram341_right 0 0 2 3 (65374326170382) true = box12112_27_gram345_right := by decide +kernel

private def box12112_27_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram345_left.bind (run row12112Orientation.signs 11 0x7285927175217285752172857521b165728351322130))).map Grid.toRows)
private def box12112_27_gram346_run0 : Option (Grid 12) := box12112_27_gram346_run0Rows.map Grid.ofRows
private theorem box12112_27_gram346_run0_eq : (box12112_27_gram345_left.bind (run row12112Orientation.signs 11 0x7285927175217285752172857521b165728351322130)) = box12112_27_gram346_run0 := by decide +kernel

private theorem box12112_27_gram346_run : box12112_27_gram345_left.bind (run row12112Orientation.signs 11 0x7285927175217285752172857521b165728351322130) = box12112_27_gram346_run0 :=
  box12112_27_gram346_run0_eq

private def box12112_27_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram346_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram346_left : Option (Grid 12) := box12112_27_gram346_leftRows.map Grid.ofRows
private theorem box12112_27_gram346_left_eq : splitChild? row12112Orientation.signs box12112_27_gram346_run0 0 0 3 6 (8754010218727) false = box12112_27_gram346_left := by decide +kernel

private def box12112_27_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram346_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram346_right : Option (Grid 12) := box12112_27_gram346_rightRows.map Grid.ofRows
private theorem box12112_27_gram346_right_eq : splitChild? row12112Orientation.signs box12112_27_gram346_run0 0 0 3 6 (8754010218727) true = box12112_27_gram346_right := by decide +kernel

private def box12112_27_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram346_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_27_gram347_run0 : Option (Grid 12) := box12112_27_gram347_run0Rows.map Grid.ofRows
private theorem box12112_27_gram347_run0_eq : (box12112_27_gram346_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_27_gram347_run0 := by decide +kernel

private theorem box12112_27_gram347_run : box12112_27_gram346_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_27_gram347_run0 :=
  box12112_27_gram347_run0_eq

private def box12112_27_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram347_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram347_left : Option (Grid 12) := box12112_27_gram347_leftRows.map Grid.ofRows
private theorem box12112_27_gram347_left_eq : splitChild? row12112Orientation.signs box12112_27_gram347_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram347_left := by decide +kernel

private def box12112_27_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram347_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram347_right : Option (Grid 12) := box12112_27_gram347_rightRows.map Grid.ofRows
private theorem box12112_27_gram347_right_eq : splitChild? row12112Orientation.signs box12112_27_gram347_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram347_right := by decide +kernel

private def box12112_27_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram347_left.bind (run row12112Orientation.signs 12 0x713272857521728575217683728391837183815286328132))).map Grid.toRows)
private def box12112_27_gram348_run0 : Option (Grid 12) := box12112_27_gram348_run0Rows.map Grid.ofRows
private theorem box12112_27_gram348_run0_eq : (box12112_27_gram347_left.bind (run row12112Orientation.signs 12 0x713272857521728575217683728391837183815286328132)) = box12112_27_gram348_run0 := by decide +kernel

private theorem box12112_27_gram348_run : box12112_27_gram347_left.bind (run row12112Orientation.signs 12 0x713272857521728575217683728391837183815286328132) = box12112_27_gram348_run0 :=
  box12112_27_gram348_run0_eq

private def box12112_27_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram348_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram348_left : Option (Grid 12) := box12112_27_gram348_leftRows.map Grid.ofRows
private theorem box12112_27_gram348_left_eq : splitChild? row12112Orientation.signs box12112_27_gram348_run0 0 0 2 3 (59183619265019) false = box12112_27_gram348_left := by decide +kernel

private def box12112_27_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram348_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram348_right : Option (Grid 12) := box12112_27_gram348_rightRows.map Grid.ofRows
private theorem box12112_27_gram348_right_eq : splitChild? row12112Orientation.signs box12112_27_gram348_run0 0 0 2 3 (59183619265019) true = box12112_27_gram348_right := by decide +kernel

private def box12112_27_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram348_left.bind (run row12112Orientation.signs 32 0x619464818690648090868163849190714031869091839362906270324391927190719286728391837063936290628652815280528632653281327132613251326032503292712130))).map Grid.toRows)
private def box12112_27_gram349_run0 : Option (Grid 12) := box12112_27_gram349_run0Rows.map Grid.ofRows
private theorem box12112_27_gram349_run0_eq : (box12112_27_gram348_left.bind (run row12112Orientation.signs 32 0x619464818690648090868163849190714031869091839362906270324391927190719286728391837063936290628652815280528632653281327132613251326032503292712130)) = box12112_27_gram349_run0 := by decide +kernel

private def box12112_27_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram349_run0.bind (run row12112Orientation.signs 4 0x6194648186906480))).map Grid.toRows)
private def box12112_27_gram349_run32 : Option (Grid 12) := box12112_27_gram349_run32Rows.map Grid.ofRows
private theorem box12112_27_gram349_run32_eq : (box12112_27_gram349_run0.bind (run row12112Orientation.signs 4 0x6194648186906480)) = box12112_27_gram349_run32 := by decide +kernel

private theorem box12112_27_gram349_run : box12112_27_gram348_left.bind (run row12112Orientation.signs 36 0x619464818690648090868163849190714031869091839362906270324391927190719286728391837063936290628652815280528632653281327132613251326032503292712130) = box12112_27_gram349_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464818690648090868163849190714031869091839362906270324391927190719286728391837063936290628652815280528632653281327132613251326032503292712130 box12112_27_gram349_run0_eq (box12112_27_gram349_run32_eq)

def box12112_27_gram349 : Tree 12 := .close 36 0x619464818690648090868163849190714031869091839362906270324391927190719286728391837063936290628652815280528632653281327132613251326032503292712130
private theorem box12112_27_gram349_checked : box12112_27_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram349_run (by decide +kernel)

private def box12112_27_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram348_right.bind (run row12112Orientation.signs 13 0x8196816386929271928672839183867386327632813261322130))).map Grid.toRows)
private def box12112_27_gram350_run0 : Option (Grid 12) := box12112_27_gram350_run0Rows.map Grid.ofRows
private theorem box12112_27_gram350_run0_eq : (box12112_27_gram348_right.bind (run row12112Orientation.signs 13 0x8196816386929271928672839183867386327632813261322130)) = box12112_27_gram350_run0 := by decide +kernel

private theorem box12112_27_gram350_run : box12112_27_gram348_right.bind (run row12112Orientation.signs 13 0x8196816386929271928672839183867386327632813261322130) = box12112_27_gram350_run0 :=
  box12112_27_gram350_run0_eq

def box12112_27_gram350 : Tree 12 := .close 13 0x8196816386929271928672839183867386327632813261322130
private theorem box12112_27_gram350_checked : box12112_27_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram350_run (by decide +kernel)

def box12112_27_gram348 : Tree 12 := .split 12 0x713272857521728575217683728391837183815286328132 2 3 (59183619265019) box12112_27_gram349 box12112_27_gram350
private theorem box12112_27_gram348_checked : box12112_27_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram348_run box12112_27_gram348_left_eq box12112_27_gram348_right_eq box12112_27_gram349_checked box12112_27_gram350_checked

private def box12112_27_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram347_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b372b263728353828152))).map Grid.toRows)
private def box12112_27_gram351_run0 : Option (Grid 12) := box12112_27_gram351_run0Rows.map Grid.ofRows
private theorem box12112_27_gram351_run0_eq : (box12112_27_gram347_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b372b263728353828152)) = box12112_27_gram351_run0 := by decide +kernel

private theorem box12112_27_gram351_run : box12112_27_gram347_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b372b263728353828152) = box12112_27_gram351_run0 :=
  box12112_27_gram351_run0_eq

private def box12112_27_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram351_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram351_left : Option (Grid 12) := box12112_27_gram351_leftRows.map Grid.ofRows
private theorem box12112_27_gram351_left_eq : splitChild? row12112Orientation.signs box12112_27_gram351_run0 0 0 2 3 (59183619265019) false = box12112_27_gram351_left := by decide +kernel

private def box12112_27_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram351_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram351_right : Option (Grid 12) := box12112_27_gram351_rightRows.map Grid.ofRows
private theorem box12112_27_gram351_right_eq : splitChild? row12112Orientation.signs box12112_27_gram351_run0 0 0 2 3 (59183619265019) true = box12112_27_gram351_right := by decide +kernel

private def box12112_27_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram351_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram352_run0 : Option (Grid 12) := box12112_27_gram352_run0Rows.map Grid.ofRows
private theorem box12112_27_gram352_run0_eq : (box12112_27_gram351_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_27_gram352_run0 := by decide +kernel

private theorem box12112_27_gram352_run : box12112_27_gram351_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_27_gram352_run0 :=
  box12112_27_gram352_run0_eq

def box12112_27_gram352 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_27_gram352_checked : box12112_27_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram352_run (by decide +kernel)

private def box12112_27_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram351_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b2635382936265328132713251322130))).map Grid.toRows)
private def box12112_27_gram353_run0 : Option (Grid 12) := box12112_27_gram353_run0Rows.map Grid.ofRows
private theorem box12112_27_gram353_run0_eq : (box12112_27_gram351_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b2635382936265328132713251322130)) = box12112_27_gram353_run0 := by decide +kernel

private theorem box12112_27_gram353_run : box12112_27_gram351_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b2635382936265328132713251322130) = box12112_27_gram353_run0 :=
  box12112_27_gram353_run0_eq

def box12112_27_gram353 : Tree 12 := .close 14 0x21b7b1a5a19472839183b563b2635382936265328132713251322130
private theorem box12112_27_gram353_checked : box12112_27_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram353_run (by decide +kernel)

def box12112_27_gram351 : Tree 12 := .split 11 0xb372b263b372b263b372b263b372b263728353828152 2 3 (59183619265019) box12112_27_gram352 box12112_27_gram353
private theorem box12112_27_gram351_checked : box12112_27_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram351_run box12112_27_gram351_left_eq box12112_27_gram351_right_eq box12112_27_gram352_checked box12112_27_gram353_checked

def box12112_27_gram347 : Tree 12 := .split 1 0x9362 2 8 (-129890654105475) box12112_27_gram348 box12112_27_gram351
private theorem box12112_27_gram347_checked : box12112_27_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram347_run box12112_27_gram347_left_eq box12112_27_gram347_right_eq box12112_27_gram348_checked box12112_27_gram351_checked

private def box12112_27_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram346_right.bind (run row12112Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12112_27_gram354_run0 : Option (Grid 12) := box12112_27_gram354_run0Rows.map Grid.ofRows
private theorem box12112_27_gram354_run0_eq : (box12112_27_gram346_right.bind (run row12112Orientation.signs 2 0x90626032)) = box12112_27_gram354_run0 := by decide +kernel

private theorem box12112_27_gram354_run : box12112_27_gram346_right.bind (run row12112Orientation.signs 2 0x90626032) = box12112_27_gram354_run0 :=
  box12112_27_gram354_run0_eq

private def box12112_27_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram354_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram354_left : Option (Grid 12) := box12112_27_gram354_leftRows.map Grid.ofRows
private theorem box12112_27_gram354_left_eq : splitChild? row12112Orientation.signs box12112_27_gram354_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram354_left := by decide +kernel

private def box12112_27_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram354_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram354_right : Option (Grid 12) := box12112_27_gram354_rightRows.map Grid.ofRows
private theorem box12112_27_gram354_right_eq : splitChild? row12112Orientation.signs box12112_27_gram354_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram354_right := by decide +kernel

private def box12112_27_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram354_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372907175217285b2637063b3727632713275217285a1949183b263936271329271752172859183936275217283718381528132))).map Grid.toRows)
private def box12112_27_gram355_run0 : Option (Grid 12) := box12112_27_gram355_run0Rows.map Grid.ofRows
private theorem box12112_27_gram355_run0_eq : (box12112_27_gram354_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372907175217285b2637063b3727632713275217285a1949183b263936271329271752172859183936275217283718381528132)) = box12112_27_gram355_run0 := by decide +kernel

private def box12112_27_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram355_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_27_gram355_run32 : Option (Grid 12) := box12112_27_gram355_run32Rows.map Grid.ofRows
private theorem box12112_27_gram355_run32_eq : (box12112_27_gram355_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372)) = box12112_27_gram355_run32 := by decide +kernel

private theorem box12112_27_gram355_run : box12112_27_gram354_left.bind (run row12112Orientation.signs 40 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372907175217285b2637063b3727632713275217285a1949183b263936271329271752172859183936275217283718381528132) = box12112_27_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372907175217285b2637063b3727632713275217285a1949183b263936271329271752172859183936275217283718381528132 box12112_27_gram355_run0_eq (box12112_27_gram355_run32_eq)

private def box12112_27_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram355_run32 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram355_left : Option (Grid 12) := box12112_27_gram355_leftRows.map Grid.ofRows
private theorem box12112_27_gram355_left_eq : splitChild? row12112Orientation.signs box12112_27_gram355_run32 0 0 2 3 (59183619265019) false = box12112_27_gram355_left := by decide +kernel

private def box12112_27_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram355_run32 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram355_right : Option (Grid 12) := box12112_27_gram355_rightRows.map Grid.ofRows
private theorem box12112_27_gram355_right_eq : splitChild? row12112Orientation.signs box12112_27_gram355_run32 0 0 2 3 (59183619265019) true = box12112_27_gram355_right := by decide +kernel

private def box12112_27_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram355_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57283b563b263b3726532b13251322130))).map Grid.toRows)
private def box12112_27_gram356_run0 : Option (Grid 12) := box12112_27_gram356_run0Rows.map Grid.ofRows
private theorem box12112_27_gram356_run0_eq : (box12112_27_gram355_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57283b563b263b3726532b13251322130)) = box12112_27_gram356_run0 := by decide +kernel

private theorem box12112_27_gram356_run : box12112_27_gram355_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57283b563b263b3726532b13251322130) = box12112_27_gram356_run0 :=
  box12112_27_gram356_run0_eq

def box12112_27_gram356 : Tree 12 := .close 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57283b563b263b3726532b13251322130
private theorem box12112_27_gram356_checked : box12112_27_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram356_run (by decide +kernel)

private def box12112_27_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram355_right.bind (run row12112Orientation.signs 32 0x84624281846186418690648061988196908642939183936290628491439190718690928691837183867370639362906281528052863276328132613251326032503292712130))).map Grid.toRows)
private def box12112_27_gram357_run0 : Option (Grid 12) := box12112_27_gram357_run0Rows.map Grid.ofRows
private theorem box12112_27_gram357_run0_eq : (box12112_27_gram355_right.bind (run row12112Orientation.signs 32 0x84624281846186418690648061988196908642939183936290628491439190718690928691837183867370639362906281528052863276328132613251326032503292712130)) = box12112_27_gram357_run0 := by decide +kernel

private def box12112_27_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram357_run0.bind (run row12112Orientation.signs 3 0x846242818461))).map Grid.toRows)
private def box12112_27_gram357_run32 : Option (Grid 12) := box12112_27_gram357_run32Rows.map Grid.ofRows
private theorem box12112_27_gram357_run32_eq : (box12112_27_gram357_run0.bind (run row12112Orientation.signs 3 0x846242818461)) = box12112_27_gram357_run32 := by decide +kernel

private theorem box12112_27_gram357_run : box12112_27_gram355_right.bind (run row12112Orientation.signs 35 0x84624281846186418690648061988196908642939183936290628491439190718690928691837183867370639362906281528052863276328132613251326032503292712130) = box12112_27_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x84624281846186418690648061988196908642939183936290628491439190718690928691837183867370639362906281528052863276328132613251326032503292712130 box12112_27_gram357_run0_eq (box12112_27_gram357_run32_eq)

def box12112_27_gram357 : Tree 12 := .close 35 0x84624281846186418690648061988196908642939183936290628491439190718690928691837183867370639362906281528052863276328132613251326032503292712130
private theorem box12112_27_gram357_checked : box12112_27_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram357_run (by decide +kernel)

def box12112_27_gram355 : Tree 12 := .split 40 0xb263b372b263b372b263b372b263b372b263b372b263b3727285b263b372907175217285b2637063b3727632713275217285a1949183b263936271329271752172859183936275217283718381528132 2 3 (59183619265019) box12112_27_gram356 box12112_27_gram357
private theorem box12112_27_gram355_checked : box12112_27_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram355_run box12112_27_gram355_left_eq box12112_27_gram355_right_eq box12112_27_gram356_checked box12112_27_gram357_checked

private def box12112_27_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram354_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263815272835382))).map Grid.toRows)
private def box12112_27_gram358_run0 : Option (Grid 12) := box12112_27_gram358_run0Rows.map Grid.ofRows
private theorem box12112_27_gram358_run0_eq : (box12112_27_gram354_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263815272835382)) = box12112_27_gram358_run0 := by decide +kernel

private theorem box12112_27_gram358_run : box12112_27_gram354_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263815272835382) = box12112_27_gram358_run0 :=
  box12112_27_gram358_run0_eq

private def box12112_27_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram358_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram358_left : Option (Grid 12) := box12112_27_gram358_leftRows.map Grid.ofRows
private theorem box12112_27_gram358_left_eq : splitChild? row12112Orientation.signs box12112_27_gram358_run0 0 0 2 3 (59183619265019) false = box12112_27_gram358_left := by decide +kernel

private def box12112_27_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram358_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram358_right : Option (Grid 12) := box12112_27_gram358_rightRows.map Grid.ofRows
private theorem box12112_27_gram358_right_eq : splitChild? row12112Orientation.signs box12112_27_gram358_run0 0 0 2 3 (59183619265019) true = box12112_27_gram358_right := by decide +kernel

private def box12112_27_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram358_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b563518293626532b13281322130))).map Grid.toRows)
private def box12112_27_gram359_run0 : Option (Grid 12) := box12112_27_gram359_run0Rows.map Grid.ofRows
private theorem box12112_27_gram359_run0_eq : (box12112_27_gram358_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b563518293626532b13281322130)) = box12112_27_gram359_run0 := by decide +kernel

private theorem box12112_27_gram359_run : box12112_27_gram358_left.bind (run row12112Orientation.signs 10 0xb1a5a1949183b563518293626532b13281322130) = box12112_27_gram359_run0 :=
  box12112_27_gram359_run0_eq

def box12112_27_gram359 : Tree 12 := .close 10 0xb1a5a1949183b563518293626532b13281322130
private theorem box12112_27_gram359_checked : box12112_27_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram358_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram359_run (by decide +kernel)

private def box12112_27_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram358_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram360_run0 : Option (Grid 12) := box12112_27_gram360_run0Rows.map Grid.ofRows
private theorem box12112_27_gram360_run0_eq : (box12112_27_gram358_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130)) = box12112_27_gram360_run0 := by decide +kernel

private theorem box12112_27_gram360_run : box12112_27_gram358_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130) = box12112_27_gram360_run0 :=
  box12112_27_gram360_run0_eq

def box12112_27_gram360 : Tree 12 := .close 11 0xb1a5a1949183b563538293626532b132813251322130
private theorem box12112_27_gram360_checked : box12112_27_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram360_run (by decide +kernel)

def box12112_27_gram358 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263815272835382 2 3 (59183619265019) box12112_27_gram359 box12112_27_gram360
private theorem box12112_27_gram358_checked : box12112_27_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram358_run box12112_27_gram358_left_eq box12112_27_gram358_right_eq box12112_27_gram359_checked box12112_27_gram360_checked

def box12112_27_gram354 : Tree 12 := .split 2 0x90626032 2 8 (-129890654105475) box12112_27_gram355 box12112_27_gram358
private theorem box12112_27_gram354_checked : box12112_27_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram354_run box12112_27_gram354_left_eq box12112_27_gram354_right_eq box12112_27_gram355_checked box12112_27_gram358_checked

def box12112_27_gram346 : Tree 12 := .split 11 0x7285927175217285752172857521b165728351322130 3 6 (8754010218727) box12112_27_gram347 box12112_27_gram354
private theorem box12112_27_gram346_checked : box12112_27_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram346_run box12112_27_gram346_left_eq box12112_27_gram346_right_eq box12112_27_gram347_checked box12112_27_gram354_checked

private def box12112_27_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram345_right.bind (run row12112Orientation.signs 12 0x728592717521728371837263425381528132513250322130))).map Grid.toRows)
private def box12112_27_gram361_run0 : Option (Grid 12) := box12112_27_gram361_run0Rows.map Grid.ofRows
private theorem box12112_27_gram361_run0_eq : (box12112_27_gram345_right.bind (run row12112Orientation.signs 12 0x728592717521728371837263425381528132513250322130)) = box12112_27_gram361_run0 := by decide +kernel

private theorem box12112_27_gram361_run : box12112_27_gram345_right.bind (run row12112Orientation.signs 12 0x728592717521728371837263425381528132513250322130) = box12112_27_gram361_run0 :=
  box12112_27_gram361_run0_eq

private def box12112_27_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram361_run0 0 0 3 6 (8754010218727) false).map Grid.toRows)
private def box12112_27_gram361_left : Option (Grid 12) := box12112_27_gram361_leftRows.map Grid.ofRows
private theorem box12112_27_gram361_left_eq : splitChild? row12112Orientation.signs box12112_27_gram361_run0 0 0 3 6 (8754010218727) false = box12112_27_gram361_left := by decide +kernel

private def box12112_27_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram361_run0 0 0 3 6 (8754010218727) true).map Grid.toRows)
private def box12112_27_gram361_right : Option (Grid 12) := box12112_27_gram361_rightRows.map Grid.ofRows
private theorem box12112_27_gram361_right_eq : splitChild? row12112Orientation.signs box12112_27_gram361_run0 0 0 3 6 (8754010218727) true = box12112_27_gram361_right := by decide +kernel

private def box12112_27_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram361_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032))).map Grid.toRows)
private def box12112_27_gram362_run0 : Option (Grid 12) := box12112_27_gram362_run0Rows.map Grid.ofRows
private theorem box12112_27_gram362_run0_eq : (box12112_27_gram361_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032)) = box12112_27_gram362_run0 := by decide +kernel

private theorem box12112_27_gram362_run : box12112_27_gram361_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032) = box12112_27_gram362_run0 :=
  box12112_27_gram362_run0_eq

private def box12112_27_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram362_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram362_left : Option (Grid 12) := box12112_27_gram362_leftRows.map Grid.ofRows
private theorem box12112_27_gram362_left_eq : splitChild? row12112Orientation.signs box12112_27_gram362_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram362_left := by decide +kernel

private def box12112_27_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram362_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram362_right : Option (Grid 12) := box12112_27_gram362_rightRows.map Grid.ofRows
private theorem box12112_27_gram362_right_eq : splitChild? row12112Orientation.signs box12112_27_gram362_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram362_right := by decide +kernel

private def box12112_27_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram362_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_27_gram363_run0 : Option (Grid 12) := box12112_27_gram363_run0Rows.map Grid.ofRows
private theorem box12112_27_gram363_run0_eq : (box12112_27_gram362_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_27_gram363_run0 := by decide +kernel

private theorem box12112_27_gram363_run : box12112_27_gram362_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_27_gram363_run0 :=
  box12112_27_gram363_run0_eq

def box12112_27_gram363 : Tree 12 := .close 2 0x82968632
private theorem box12112_27_gram363_checked : box12112_27_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram363_run (by decide +kernel)

private def box12112_27_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram362_right.bind (run row12112Orientation.signs 2 0x90719031))).map Grid.toRows)
private def box12112_27_gram364_run0 : Option (Grid 12) := box12112_27_gram364_run0Rows.map Grid.ofRows
private theorem box12112_27_gram364_run0_eq : (box12112_27_gram362_right.bind (run row12112Orientation.signs 2 0x90719031)) = box12112_27_gram364_run0 := by decide +kernel

private theorem box12112_27_gram364_run : box12112_27_gram362_right.bind (run row12112Orientation.signs 2 0x90719031) = box12112_27_gram364_run0 :=
  box12112_27_gram364_run0_eq

private def box12112_27_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram364_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram364_left : Option (Grid 12) := box12112_27_gram364_leftRows.map Grid.ofRows
private theorem box12112_27_gram364_left_eq : splitChild? row12112Orientation.signs box12112_27_gram364_run0 0 0 2 3 (71565033075745) false = box12112_27_gram364_left := by decide +kernel

private def box12112_27_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram364_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram364_right : Option (Grid 12) := box12112_27_gram364_rightRows.map Grid.ofRows
private theorem box12112_27_gram364_right_eq : splitChild? row12112Orientation.signs box12112_27_gram364_run0 0 0 2 3 (71565033075745) true = box12112_27_gram364_right := by decide +kernel

private def box12112_27_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram364_left.bind (run row12112Orientation.signs 29 0x63106198819681638692927192869183718381639382936292718690928672839183718390628652815280528632653281326132603250322130))).map Grid.toRows)
private def box12112_27_gram365_run0 : Option (Grid 12) := box12112_27_gram365_run0Rows.map Grid.ofRows
private theorem box12112_27_gram365_run0_eq : (box12112_27_gram364_left.bind (run row12112Orientation.signs 29 0x63106198819681638692927192869183718381639382936292718690928672839183718390628652815280528632653281326132603250322130)) = box12112_27_gram365_run0 := by decide +kernel

private theorem box12112_27_gram365_run : box12112_27_gram364_left.bind (run row12112Orientation.signs 29 0x63106198819681638692927192869183718381639382936292718690928672839183718390628652815280528632653281326132603250322130) = box12112_27_gram365_run0 :=
  box12112_27_gram365_run0_eq

def box12112_27_gram365 : Tree 12 := .close 29 0x63106198819681638692927192869183718381639382936292718690928672839183718390628652815280528632653281326132603250322130
private theorem box12112_27_gram365_checked : box12112_27_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram365_run (by decide +kernel)

private def box12112_27_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram364_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_27_gram366_run0 : Option (Grid 12) := box12112_27_gram366_run0Rows.map Grid.ofRows
private theorem box12112_27_gram366_run0_eq : (box12112_27_gram364_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_27_gram366_run0 := by decide +kernel

private theorem box12112_27_gram366_run : box12112_27_gram364_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_27_gram366_run0 :=
  box12112_27_gram366_run0_eq

def box12112_27_gram366 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_27_gram366_checked : box12112_27_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram366_run (by decide +kernel)

def box12112_27_gram364 : Tree 12 := .split 2 0x90719031 2 3 (71565033075745) box12112_27_gram365 box12112_27_gram366
private theorem box12112_27_gram364_checked : box12112_27_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram364_run box12112_27_gram364_left_eq box12112_27_gram364_right_eq box12112_27_gram365_checked box12112_27_gram366_checked

def box12112_27_gram362 : Tree 12 := .split 7 0x7063927176839183936286326032 2 8 (-129890654105475) box12112_27_gram363 box12112_27_gram364
private theorem box12112_27_gram362_checked : box12112_27_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram362_run box12112_27_gram362_left_eq box12112_27_gram362_right_eq box12112_27_gram363_checked box12112_27_gram364_checked

private def box12112_27_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram361_right.bind (run row12112Orientation.signs 9 0x927190719183867370639362906276326032))).map Grid.toRows)
private def box12112_27_gram367_run0 : Option (Grid 12) := box12112_27_gram367_run0Rows.map Grid.ofRows
private theorem box12112_27_gram367_run0_eq : (box12112_27_gram361_right.bind (run row12112Orientation.signs 9 0x927190719183867370639362906276326032)) = box12112_27_gram367_run0 := by decide +kernel

private theorem box12112_27_gram367_run : box12112_27_gram361_right.bind (run row12112Orientation.signs 9 0x927190719183867370639362906276326032) = box12112_27_gram367_run0 :=
  box12112_27_gram367_run0_eq

private def box12112_27_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram367_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram367_left : Option (Grid 12) := box12112_27_gram367_leftRows.map Grid.ofRows
private theorem box12112_27_gram367_left_eq : splitChild? row12112Orientation.signs box12112_27_gram367_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram367_left := by decide +kernel

private def box12112_27_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram367_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram367_right : Option (Grid 12) := box12112_27_gram367_rightRows.map Grid.ofRows
private theorem box12112_27_gram367_right_eq : splitChild? row12112Orientation.signs box12112_27_gram367_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram367_right := by decide +kernel

private def box12112_27_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram367_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728380528632))).map Grid.toRows)
private def box12112_27_gram368_run0 : Option (Grid 12) := box12112_27_gram368_run0Rows.map Grid.ofRows
private theorem box12112_27_gram368_run0_eq : (box12112_27_gram367_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728380528632)) = box12112_27_gram368_run0 := by decide +kernel

private theorem box12112_27_gram368_run : box12112_27_gram367_left.bind (run row12112Orientation.signs 9 0x986286329271869082969286728380528632) = box12112_27_gram368_run0 :=
  box12112_27_gram368_run0_eq

def box12112_27_gram368 : Tree 12 := .close 9 0x986286329271869082969286728380528632
private theorem box12112_27_gram368_checked : box12112_27_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram367_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram368_run (by decide +kernel)

private def box12112_27_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram367_right.bind (run row12112Orientation.signs 7 0x8690867376329071728571838152))).map Grid.toRows)
private def box12112_27_gram369_run0 : Option (Grid 12) := box12112_27_gram369_run0Rows.map Grid.ofRows
private theorem box12112_27_gram369_run0_eq : (box12112_27_gram367_right.bind (run row12112Orientation.signs 7 0x8690867376329071728571838152)) = box12112_27_gram369_run0 := by decide +kernel

private theorem box12112_27_gram369_run : box12112_27_gram367_right.bind (run row12112Orientation.signs 7 0x8690867376329071728571838152) = box12112_27_gram369_run0 :=
  box12112_27_gram369_run0_eq

private def box12112_27_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram369_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram369_left : Option (Grid 12) := box12112_27_gram369_leftRows.map Grid.ofRows
private theorem box12112_27_gram369_left_eq : splitChild? row12112Orientation.signs box12112_27_gram369_run0 0 0 2 3 (71565033075745) false = box12112_27_gram369_left := by decide +kernel

private def box12112_27_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram369_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram369_right : Option (Grid 12) := box12112_27_gram369_rightRows.map Grid.ofRows
private theorem box12112_27_gram369_right_eq : splitChild? row12112Orientation.signs box12112_27_gram369_run0 0 0 2 3 (71565033075745) true = box12112_27_gram369_right := by decide +kernel

private def box12112_27_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram369_left.bind (run row12112Orientation.signs 22 0x6194648186906430849190714031432143914210918371837063936290628152813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram370_run0 : Option (Grid 12) := box12112_27_gram370_run0Rows.map Grid.ofRows
private theorem box12112_27_gram370_run0_eq : (box12112_27_gram369_left.bind (run row12112Orientation.signs 22 0x6194648186906430849190714031432143914210918371837063936290628152813261325132603292712130)) = box12112_27_gram370_run0 := by decide +kernel

private theorem box12112_27_gram370_run : box12112_27_gram369_left.bind (run row12112Orientation.signs 22 0x6194648186906430849190714031432143914210918371837063936290628152813261325132603292712130) = box12112_27_gram370_run0 :=
  box12112_27_gram370_run0_eq

def box12112_27_gram370 : Tree 12 := .close 22 0x6194648186906430849190714031432143914210918371837063936290628152813261325132603292712130
private theorem box12112_27_gram370_checked : box12112_27_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram370_run (by decide +kernel)

private def box12112_27_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram369_right.bind (run row12112Orientation.signs 11 0x81968193918386929362927192868632813261322130))).map Grid.toRows)
private def box12112_27_gram371_run0 : Option (Grid 12) := box12112_27_gram371_run0Rows.map Grid.ofRows
private theorem box12112_27_gram371_run0_eq : (box12112_27_gram369_right.bind (run row12112Orientation.signs 11 0x81968193918386929362927192868632813261322130)) = box12112_27_gram371_run0 := by decide +kernel

private theorem box12112_27_gram371_run : box12112_27_gram369_right.bind (run row12112Orientation.signs 11 0x81968193918386929362927192868632813261322130) = box12112_27_gram371_run0 :=
  box12112_27_gram371_run0_eq

def box12112_27_gram371 : Tree 12 := .close 11 0x81968193918386929362927192868632813261322130
private theorem box12112_27_gram371_checked : box12112_27_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram371_run (by decide +kernel)

def box12112_27_gram369 : Tree 12 := .split 7 0x8690867376329071728571838152 2 3 (71565033075745) box12112_27_gram370 box12112_27_gram371
private theorem box12112_27_gram369_checked : box12112_27_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram369_run box12112_27_gram369_left_eq box12112_27_gram369_right_eq box12112_27_gram370_checked box12112_27_gram371_checked

def box12112_27_gram367 : Tree 12 := .split 9 0x927190719183867370639362906276326032 2 8 (-129890654105475) box12112_27_gram368 box12112_27_gram369
private theorem box12112_27_gram367_checked : box12112_27_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram367_run box12112_27_gram367_left_eq box12112_27_gram367_right_eq box12112_27_gram368_checked box12112_27_gram369_checked

def box12112_27_gram361 : Tree 12 := .split 12 0x728592717521728371837263425381528132513250322130 3 6 (8754010218727) box12112_27_gram362 box12112_27_gram367
private theorem box12112_27_gram361_checked : box12112_27_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram361_run box12112_27_gram361_left_eq box12112_27_gram361_right_eq box12112_27_gram362_checked box12112_27_gram367_checked

def box12112_27_gram345 : Tree 12 := .split 0 0x0 2 3 (65374326170382) box12112_27_gram346 box12112_27_gram361
private theorem box12112_27_gram345_checked : box12112_27_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram345_run box12112_27_gram345_left_eq box12112_27_gram345_right_eq box12112_27_gram346_checked box12112_27_gram361_checked

def box12112_27_gram341 : Tree 12 := .split 7 0x8673516350635162653261326032 2 8 (-141186272924060) box12112_27_gram342 box12112_27_gram345
private theorem box12112_27_gram341_checked : box12112_27_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram341_run box12112_27_gram341_left_eq box12112_27_gram341_right_eq box12112_27_gram342_checked box12112_27_gram345_checked

def box12112_27_gram323 : Tree 12 := .split 2 0x72832130 3 6 (-3022811876381) box12112_27_gram324 box12112_27_gram341
theorem box12112_27_gram323_checked : box12112_27_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram323_run box12112_27_gram323_left_eq box12112_27_gram323_right_eq box12112_27_gram324_checked box12112_27_gram341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
