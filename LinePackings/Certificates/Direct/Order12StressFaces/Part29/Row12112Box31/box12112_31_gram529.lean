module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram415_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram529_run0 : Option (Grid 12) := box12112_31_gram529_run0Rows.map Grid.ofRows
private theorem box12112_31_gram529_run0_eq : (box12112_31_gram415_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram529_run0 := by decide +kernel

private theorem box12112_31_gram529_run : box12112_31_gram415_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram529_run0 :=
  box12112_31_gram529_run0_eq

private def box12112_31_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram529_run0 0 0 2 3 (61841567770967) false).map Grid.toRows)
private def box12112_31_gram529_left : Option (Grid 12) := box12112_31_gram529_leftRows.map Grid.ofRows
private theorem box12112_31_gram529_left_eq : splitChild? row12112Orientation.signs box12112_31_gram529_run0 0 0 2 3 (61841567770967) false = box12112_31_gram529_left := by decide +kernel

private def box12112_31_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram529_run0 0 0 2 3 (61841567770967) true).map Grid.toRows)
private def box12112_31_gram529_right : Option (Grid 12) := box12112_31_gram529_rightRows.map Grid.ofRows
private theorem box12112_31_gram529_right_eq : splitChild? row12112Orientation.signs box12112_31_gram529_run0 0 0 2 3 (61841567770967) true = box12112_31_gram529_right := by decide +kernel

private def box12112_31_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram529_left.bind (run row12112Orientation.signs 3 0x608286526532))).map Grid.toRows)
private def box12112_31_gram530_run0 : Option (Grid 12) := box12112_31_gram530_run0Rows.map Grid.ofRows
private theorem box12112_31_gram530_run0_eq : (box12112_31_gram529_left.bind (run row12112Orientation.signs 3 0x608286526532)) = box12112_31_gram530_run0 := by decide +kernel

private theorem box12112_31_gram530_run : box12112_31_gram529_left.bind (run row12112Orientation.signs 3 0x608286526532) = box12112_31_gram530_run0 :=
  box12112_31_gram530_run0_eq

private def box12112_31_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram530_run0 0 0 3 6 (-48061712914222) false).map Grid.toRows)
private def box12112_31_gram530_left : Option (Grid 12) := box12112_31_gram530_leftRows.map Grid.ofRows
private theorem box12112_31_gram530_left_eq : splitChild? row12112Orientation.signs box12112_31_gram530_run0 0 0 3 6 (-48061712914222) false = box12112_31_gram530_left := by decide +kernel

private def box12112_31_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram530_run0 0 0 3 6 (-48061712914222) true).map Grid.toRows)
private def box12112_31_gram530_right : Option (Grid 12) := box12112_31_gram530_rightRows.map Grid.ofRows
private theorem box12112_31_gram530_right_eq : splitChild? row12112Orientation.signs box12112_31_gram530_run0 0 0 3 6 (-48061712914222) true = box12112_31_gram530_right := by decide +kernel

private def box12112_31_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram530_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_31_gram531_run0 : Option (Grid 12) := box12112_31_gram531_run0Rows.map Grid.ofRows
private theorem box12112_31_gram531_run0_eq : (box12112_31_gram530_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_31_gram531_run0 := by decide +kernel

private theorem box12112_31_gram531_run : box12112_31_gram530_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_31_gram531_run0 :=
  box12112_31_gram531_run0_eq

private def box12112_31_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram531_run0 0 0 2 8 (-52835198318172) false).map Grid.toRows)
private def box12112_31_gram531_left : Option (Grid 12) := box12112_31_gram531_leftRows.map Grid.ofRows
private theorem box12112_31_gram531_left_eq : splitChild? row12112Orientation.signs box12112_31_gram531_run0 0 0 2 8 (-52835198318172) false = box12112_31_gram531_left := by decide +kernel

private def box12112_31_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram531_run0 0 0 2 8 (-52835198318172) true).map Grid.toRows)
private def box12112_31_gram531_right : Option (Grid 12) := box12112_31_gram531_rightRows.map Grid.ofRows
private theorem box12112_31_gram531_right_eq : splitChild? row12112Orientation.signs box12112_31_gram531_run0 0 0 2 8 (-52835198318172) true = box12112_31_gram531_right := by decide +kernel

private def box12112_31_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram531_left.bind (run row12112Orientation.signs 4 0x4298928393629286))).map Grid.toRows)
private def box12112_31_gram532_run0 : Option (Grid 12) := box12112_31_gram532_run0Rows.map Grid.ofRows
private theorem box12112_31_gram532_run0_eq : (box12112_31_gram531_left.bind (run row12112Orientation.signs 4 0x4298928393629286)) = box12112_31_gram532_run0 := by decide +kernel

private theorem box12112_31_gram532_run : box12112_31_gram531_left.bind (run row12112Orientation.signs 4 0x4298928393629286) = box12112_31_gram532_run0 :=
  box12112_31_gram532_run0_eq

private def box12112_31_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram532_run0 0 0 2 3 (46133835949478) false).map Grid.toRows)
private def box12112_31_gram532_left : Option (Grid 12) := box12112_31_gram532_leftRows.map Grid.ofRows
private theorem box12112_31_gram532_left_eq : splitChild? row12112Orientation.signs box12112_31_gram532_run0 0 0 2 3 (46133835949478) false = box12112_31_gram532_left := by decide +kernel

private def box12112_31_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram532_run0 0 0 2 3 (46133835949478) true).map Grid.toRows)
private def box12112_31_gram532_right : Option (Grid 12) := box12112_31_gram532_rightRows.map Grid.ofRows
private theorem box12112_31_gram532_right_eq : splitChild? row12112Orientation.signs box12112_31_gram532_run0 0 0 2 3 (46133835949478) true = box12112_31_gram532_right := by decide +kernel

private def box12112_31_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram532_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_31_gram533_run0 : Option (Grid 12) := box12112_31_gram533_run0Rows.map Grid.ofRows
private theorem box12112_31_gram533_run0_eq : (box12112_31_gram532_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_31_gram533_run0 := by decide +kernel

private theorem box12112_31_gram533_run : box12112_31_gram532_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_31_gram533_run0 :=
  box12112_31_gram533_run0_eq

def box12112_31_gram533 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_31_gram533_checked : box12112_31_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram533_run (by decide +kernel)

private def box12112_31_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram532_right.bind (run row12112Orientation.signs 5 0x21838143843243212130))).map Grid.toRows)
private def box12112_31_gram534_run0 : Option (Grid 12) := box12112_31_gram534_run0Rows.map Grid.ofRows
private theorem box12112_31_gram534_run0_eq : (box12112_31_gram532_right.bind (run row12112Orientation.signs 5 0x21838143843243212130)) = box12112_31_gram534_run0 := by decide +kernel

private theorem box12112_31_gram534_run : box12112_31_gram532_right.bind (run row12112Orientation.signs 5 0x21838143843243212130) = box12112_31_gram534_run0 :=
  box12112_31_gram534_run0_eq

def box12112_31_gram534 : Tree 12 := .close 5 0x21838143843243212130
private theorem box12112_31_gram534_checked : box12112_31_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram534_run (by decide +kernel)

def box12112_31_gram532 : Tree 12 := .split 4 0x4298928393629286 2 3 (46133835949478) box12112_31_gram533 box12112_31_gram534
private theorem box12112_31_gram532_checked : box12112_31_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram532_run box12112_31_gram532_left_eq box12112_31_gram532_right_eq box12112_31_gram533_checked box12112_31_gram534_checked

private def box12112_31_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram531_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298928632868632))).map Grid.toRows)
private def box12112_31_gram535_run0 : Option (Grid 12) := box12112_31_gram535_run0Rows.map Grid.ofRows
private theorem box12112_31_gram535_run0_eq : (box12112_31_gram531_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298928632868632)) = box12112_31_gram535_run0 := by decide +kernel

private theorem box12112_31_gram535_run : box12112_31_gram531_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298928632868632) = box12112_31_gram535_run0 :=
  box12112_31_gram535_run0_eq

def box12112_31_gram535 : Tree 12 := .close 9 0x814384328132432121304298928632868632
private theorem box12112_31_gram535_checked : box12112_31_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram535_run (by decide +kernel)

def box12112_31_gram531 : Tree 12 := .split 1 0x8632 2 8 (-52835198318172) box12112_31_gram532 box12112_31_gram535
private theorem box12112_31_gram531_checked : box12112_31_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram531_run box12112_31_gram531_left_eq box12112_31_gram531_right_eq box12112_31_gram532_checked box12112_31_gram535_checked

private def box12112_31_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram530_right.bind (run row12112Orientation.signs 12 0x864384314321213042989286328682638163863261326130))).map Grid.toRows)
private def box12112_31_gram536_run0 : Option (Grid 12) := box12112_31_gram536_run0Rows.map Grid.ofRows
private theorem box12112_31_gram536_run0_eq : (box12112_31_gram530_right.bind (run row12112Orientation.signs 12 0x864384314321213042989286328682638163863261326130)) = box12112_31_gram536_run0 := by decide +kernel

private theorem box12112_31_gram536_run : box12112_31_gram530_right.bind (run row12112Orientation.signs 12 0x864384314321213042989286328682638163863261326130) = box12112_31_gram536_run0 :=
  box12112_31_gram536_run0_eq

def box12112_31_gram536 : Tree 12 := .close 12 0x864384314321213042989286328682638163863261326130
private theorem box12112_31_gram536_checked : box12112_31_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram536_run (by decide +kernel)

def box12112_31_gram530 : Tree 12 := .split 3 0x608286526532 3 6 (-48061712914222) box12112_31_gram531 box12112_31_gram536
private theorem box12112_31_gram530_checked : box12112_31_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram530_run box12112_31_gram530_left_eq box12112_31_gram530_right_eq box12112_31_gram531_checked box12112_31_gram536_checked

private def box12112_31_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram529_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_31_gram537_run0 : Option (Grid 12) := box12112_31_gram537_run0Rows.map Grid.ofRows
private theorem box12112_31_gram537_run0_eq : (box12112_31_gram529_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_31_gram537_run0 := by decide +kernel

private theorem box12112_31_gram537_run : box12112_31_gram529_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_31_gram537_run0 :=
  box12112_31_gram537_run0_eq

private def box12112_31_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_run0 0 0 3 6 (-48061712914222) false).map Grid.toRows)
private def box12112_31_gram537_left : Option (Grid 12) := box12112_31_gram537_leftRows.map Grid.ofRows
private theorem box12112_31_gram537_left_eq : splitChild? row12112Orientation.signs box12112_31_gram537_run0 0 0 3 6 (-48061712914222) false = box12112_31_gram537_left := by decide +kernel

private def box12112_31_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_run0 0 0 3 6 (-48061712914222) true).map Grid.toRows)
private def box12112_31_gram537_right : Option (Grid 12) := box12112_31_gram537_rightRows.map Grid.ofRows
private theorem box12112_31_gram537_right_eq : splitChild? row12112Orientation.signs box12112_31_gram537_run0 0 0 3 6 (-48061712914222) true = box12112_31_gram537_right := by decide +kernel

private theorem box12112_31_gram538_run : box12112_31_gram537_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram537_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram537_left

private def box12112_31_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_left 0 0 2 8 (-52835198318172) false).map Grid.toRows)
private def box12112_31_gram538_left : Option (Grid 12) := box12112_31_gram538_leftRows.map Grid.ofRows
private theorem box12112_31_gram538_left_eq : splitChild? row12112Orientation.signs box12112_31_gram537_left 0 0 2 8 (-52835198318172) false = box12112_31_gram538_left := by decide +kernel

private def box12112_31_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_left 0 0 2 8 (-52835198318172) true).map Grid.toRows)
private def box12112_31_gram538_right : Option (Grid 12) := box12112_31_gram538_rightRows.map Grid.ofRows
private theorem box12112_31_gram538_right_eq : splitChild? row12112Orientation.signs box12112_31_gram537_left 0 0 2 8 (-52835198318172) true = box12112_31_gram538_right := by decide +kernel

private theorem box12112_31_gram539_run : box12112_31_gram538_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram538_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram538_left

private def box12112_31_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram538_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram539_left : Option (Grid 12) := box12112_31_gram539_leftRows.map Grid.ofRows
private theorem box12112_31_gram539_left_eq : splitChild? row12112Orientation.signs box12112_31_gram538_left 0 0 2 3 (77549299592455) false = box12112_31_gram539_left := by decide +kernel

private def box12112_31_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram538_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram539_right : Option (Grid 12) := box12112_31_gram539_rightRows.map Grid.ofRows
private theorem box12112_31_gram539_right_eq : splitChild? row12112Orientation.signs box12112_31_gram538_left 0 0 2 3 (77549299592455) true = box12112_31_gram539_right := by decide +kernel

private def box12112_31_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram539_left.bind (run row12112Orientation.signs 4 0x8431842143218132))).map Grid.toRows)
private def box12112_31_gram540_run0 : Option (Grid 12) := box12112_31_gram540_run0Rows.map Grid.ofRows
private theorem box12112_31_gram540_run0_eq : (box12112_31_gram539_left.bind (run row12112Orientation.signs 4 0x8431842143218132)) = box12112_31_gram540_run0 := by decide +kernel

private theorem box12112_31_gram540_run : box12112_31_gram539_left.bind (run row12112Orientation.signs 4 0x8431842143218132) = box12112_31_gram540_run0 :=
  box12112_31_gram540_run0_eq

def box12112_31_gram540 : Tree 12 := .close 4 0x8431842143218132
private theorem box12112_31_gram540_checked : box12112_31_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram540_run (by decide +kernel)

private def box12112_31_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram539_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130))).map Grid.toRows)
private def box12112_31_gram541_run0 : Option (Grid 12) := box12112_31_gram541_run0Rows.map Grid.ofRows
private theorem box12112_31_gram541_run0_eq : (box12112_31_gram539_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130)) = box12112_31_gram541_run0 := by decide +kernel

private theorem box12112_31_gram541_run : box12112_31_gram539_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130) = box12112_31_gram541_run0 :=
  box12112_31_gram541_run0_eq

def box12112_31_gram541 : Tree 12 := .close 9 0x842142304210845353828132403143212130
private theorem box12112_31_gram541_checked : box12112_31_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram541_run (by decide +kernel)

def box12112_31_gram539 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram540 box12112_31_gram541
private theorem box12112_31_gram539_checked : box12112_31_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram538_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram539_run box12112_31_gram539_left_eq box12112_31_gram539_right_eq box12112_31_gram540_checked box12112_31_gram541_checked

private def box12112_31_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram538_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_31_gram542_run0 : Option (Grid 12) := box12112_31_gram542_run0Rows.map Grid.ofRows
private theorem box12112_31_gram542_run0_eq : (box12112_31_gram538_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_31_gram542_run0 := by decide +kernel

private theorem box12112_31_gram542_run : box12112_31_gram538_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_31_gram542_run0 :=
  box12112_31_gram542_run0_eq

def box12112_31_gram542 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_31_gram542_checked : box12112_31_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram538_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram542_run (by decide +kernel)

def box12112_31_gram538 : Tree 12 := .split 0 0x0 2 8 (-52835198318172) box12112_31_gram539 box12112_31_gram542
private theorem box12112_31_gram538_checked : box12112_31_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram537_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram538_run box12112_31_gram538_left_eq box12112_31_gram538_right_eq box12112_31_gram539_checked box12112_31_gram542_checked

private theorem box12112_31_gram543_run : box12112_31_gram537_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram537_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram537_right

private def box12112_31_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_right 0 0 2 8 (-52835198318172) false).map Grid.toRows)
private def box12112_31_gram543_left : Option (Grid 12) := box12112_31_gram543_leftRows.map Grid.ofRows
private theorem box12112_31_gram543_left_eq : splitChild? row12112Orientation.signs box12112_31_gram537_right 0 0 2 8 (-52835198318172) false = box12112_31_gram543_left := by decide +kernel

private def box12112_31_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram537_right 0 0 2 8 (-52835198318172) true).map Grid.toRows)
private def box12112_31_gram543_right : Option (Grid 12) := box12112_31_gram543_rightRows.map Grid.ofRows
private theorem box12112_31_gram543_right_eq : splitChild? row12112Orientation.signs box12112_31_gram537_right 0 0 2 8 (-52835198318172) true = box12112_31_gram543_right := by decide +kernel

private theorem box12112_31_gram544_run : box12112_31_gram543_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram543_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram543_left

private def box12112_31_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram543_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram544_left : Option (Grid 12) := box12112_31_gram544_leftRows.map Grid.ofRows
private theorem box12112_31_gram544_left_eq : splitChild? row12112Orientation.signs box12112_31_gram543_left 0 0 2 3 (77549299592455) false = box12112_31_gram544_left := by decide +kernel

private def box12112_31_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram543_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram544_right : Option (Grid 12) := box12112_31_gram544_rightRows.map Grid.ofRows
private theorem box12112_31_gram544_right_eq : splitChild? row12112Orientation.signs box12112_31_gram543_left 0 0 2 3 (77549299592455) true = box12112_31_gram544_right := by decide +kernel

private def box12112_31_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram544_left.bind (run row12112Orientation.signs 4 0x8431842181324321))).map Grid.toRows)
private def box12112_31_gram545_run0 : Option (Grid 12) := box12112_31_gram545_run0Rows.map Grid.ofRows
private theorem box12112_31_gram545_run0_eq : (box12112_31_gram544_left.bind (run row12112Orientation.signs 4 0x8431842181324321)) = box12112_31_gram545_run0 := by decide +kernel

private theorem box12112_31_gram545_run : box12112_31_gram544_left.bind (run row12112Orientation.signs 4 0x8431842181324321) = box12112_31_gram545_run0 :=
  box12112_31_gram545_run0_eq

def box12112_31_gram545 : Tree 12 := .close 4 0x8431842181324321
private theorem box12112_31_gram545_checked : box12112_31_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram544_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram545_run (by decide +kernel)

private def box12112_31_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram544_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130))).map Grid.toRows)
private def box12112_31_gram546_run0 : Option (Grid 12) := box12112_31_gram546_run0Rows.map Grid.ofRows
private theorem box12112_31_gram546_run0_eq : (box12112_31_gram544_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130)) = box12112_31_gram546_run0 := by decide +kernel

private theorem box12112_31_gram546_run : box12112_31_gram544_right.bind (run row12112Orientation.signs 9 0x842142304210845353828132403143212130) = box12112_31_gram546_run0 :=
  box12112_31_gram546_run0_eq

def box12112_31_gram546 : Tree 12 := .close 9 0x842142304210845353828132403143212130
private theorem box12112_31_gram546_checked : box12112_31_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram546_run (by decide +kernel)

def box12112_31_gram544 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram545 box12112_31_gram546
private theorem box12112_31_gram544_checked : box12112_31_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram543_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram544_run box12112_31_gram544_left_eq box12112_31_gram544_right_eq box12112_31_gram545_checked box12112_31_gram546_checked

private def box12112_31_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram543_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_31_gram547_run0 : Option (Grid 12) := box12112_31_gram547_run0Rows.map Grid.ofRows
private theorem box12112_31_gram547_run0_eq : (box12112_31_gram543_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_31_gram547_run0 := by decide +kernel

private theorem box12112_31_gram547_run : box12112_31_gram543_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_31_gram547_run0 :=
  box12112_31_gram547_run0_eq

def box12112_31_gram547 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_31_gram547_checked : box12112_31_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram547_run (by decide +kernel)

def box12112_31_gram543 : Tree 12 := .split 0 0x0 2 8 (-52835198318172) box12112_31_gram544 box12112_31_gram547
private theorem box12112_31_gram543_checked : box12112_31_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram543_run box12112_31_gram543_left_eq box12112_31_gram543_right_eq box12112_31_gram544_checked box12112_31_gram547_checked

def box12112_31_gram537 : Tree 12 := .split 2 0x42102130 3 6 (-48061712914222) box12112_31_gram538 box12112_31_gram543
private theorem box12112_31_gram537_checked : box12112_31_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram529_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram537_run box12112_31_gram537_left_eq box12112_31_gram537_right_eq box12112_31_gram538_checked box12112_31_gram543_checked

def box12112_31_gram529 : Tree 12 := .split 1 0x4285 2 3 (61841567770967) box12112_31_gram530 box12112_31_gram537
theorem box12112_31_gram529_checked : box12112_31_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram415_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram529_run box12112_31_gram529_left_eq box12112_31_gram529_right_eq box12112_31_gram530_checked box12112_31_gram537_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
