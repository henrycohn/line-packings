module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram488_right.bind (run row12112Orientation.signs 4 0x6130428560828652))).map Grid.toRows)
private def box12112_28_gram608_run0 : Option (Grid 12) := box12112_28_gram608_run0Rows.map Grid.ofRows
private theorem box12112_28_gram608_run0_eq : (box12112_28_gram488_right.bind (run row12112Orientation.signs 4 0x6130428560828652)) = box12112_28_gram608_run0 := by decide +kernel

private theorem box12112_28_gram608_run : box12112_28_gram488_right.bind (run row12112Orientation.signs 4 0x6130428560828652) = box12112_28_gram608_run0 :=
  box12112_28_gram608_run0_eq

private def box12112_28_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram608_run0 0 0 2 3 (60399702941129) false).map Grid.toRows)
private def box12112_28_gram608_left : Option (Grid 12) := box12112_28_gram608_leftRows.map Grid.ofRows
private theorem box12112_28_gram608_left_eq : splitChild? row12112Orientation.signs box12112_28_gram608_run0 0 0 2 3 (60399702941129) false = box12112_28_gram608_left := by decide +kernel

private def box12112_28_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram608_run0 0 0 2 3 (60399702941129) true).map Grid.toRows)
private def box12112_28_gram608_right : Option (Grid 12) := box12112_28_gram608_rightRows.map Grid.ofRows
private theorem box12112_28_gram608_right_eq : splitChild? row12112Orientation.signs box12112_28_gram608_run0 0 0 2 3 (60399702941129) true = box12112_28_gram608_right := by decide +kernel

private def box12112_28_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram608_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_28_gram609_run0 : Option (Grid 12) := box12112_28_gram609_run0Rows.map Grid.ofRows
private theorem box12112_28_gram609_run0_eq : (box12112_28_gram608_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_28_gram609_run0 := by decide +kernel

private theorem box12112_28_gram609_run : box12112_28_gram608_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_28_gram609_run0 :=
  box12112_28_gram609_run0_eq

def box12112_28_gram609 : Tree 12 := .close 3 0x865286326532
private theorem box12112_28_gram609_checked : box12112_28_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram608_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram609_run (by decide +kernel)

private def box12112_28_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram608_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_28_gram610_run0 : Option (Grid 12) := box12112_28_gram610_run0Rows.map Grid.ofRows
private theorem box12112_28_gram610_run0_eq : (box12112_28_gram608_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_28_gram610_run0 := by decide +kernel

private theorem box12112_28_gram610_run : box12112_28_gram608_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_28_gram610_run0 :=
  box12112_28_gram610_run0_eq

private def box12112_28_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram610_run0 0 0 3 6 (-2567969841817) false).map Grid.toRows)
private def box12112_28_gram610_left : Option (Grid 12) := box12112_28_gram610_leftRows.map Grid.ofRows
private theorem box12112_28_gram610_left_eq : splitChild? row12112Orientation.signs box12112_28_gram610_run0 0 0 3 6 (-2567969841817) false = box12112_28_gram610_left := by decide +kernel

private def box12112_28_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram610_run0 0 0 3 6 (-2567969841817) true).map Grid.toRows)
private def box12112_28_gram610_right : Option (Grid 12) := box12112_28_gram610_rightRows.map Grid.ofRows
private theorem box12112_28_gram610_right_eq : splitChild? row12112Orientation.signs box12112_28_gram610_run0 0 0 3 6 (-2567969841817) true = box12112_28_gram610_right := by decide +kernel

private def box12112_28_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram610_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_28_gram611_run0 : Option (Grid 12) := box12112_28_gram611_run0Rows.map Grid.ofRows
private theorem box12112_28_gram611_run0_eq : (box12112_28_gram610_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_28_gram611_run0 := by decide +kernel

private theorem box12112_28_gram611_run : box12112_28_gram610_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_28_gram611_run0 :=
  box12112_28_gram611_run0_eq

private def box12112_28_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram611_run0 0 0 2 8 (-51324154950002) false).map Grid.toRows)
private def box12112_28_gram611_left : Option (Grid 12) := box12112_28_gram611_leftRows.map Grid.ofRows
private theorem box12112_28_gram611_left_eq : splitChild? row12112Orientation.signs box12112_28_gram611_run0 0 0 2 8 (-51324154950002) false = box12112_28_gram611_left := by decide +kernel

private def box12112_28_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram611_run0 0 0 2 8 (-51324154950002) true).map Grid.toRows)
private def box12112_28_gram611_right : Option (Grid 12) := box12112_28_gram611_rightRows.map Grid.ofRows
private theorem box12112_28_gram611_right_eq : splitChild? row12112Orientation.signs box12112_28_gram611_run0 0 0 2 8 (-51324154950002) true = box12112_28_gram611_right := by decide +kernel

private def box12112_28_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram611_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132))).map Grid.toRows)
private def box12112_28_gram612_run0 : Option (Grid 12) := box12112_28_gram612_run0Rows.map Grid.ofRows
private theorem box12112_28_gram612_run0_eq : (box12112_28_gram611_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132)) = box12112_28_gram612_run0 := by decide +kernel

private theorem box12112_28_gram612_run : box12112_28_gram611_left.bind (run row12112Orientation.signs 7 0x4031432140214285438184218132) = box12112_28_gram612_run0 :=
  box12112_28_gram612_run0_eq

def box12112_28_gram612 : Tree 12 := .close 7 0x4031432140214285438184218132
private theorem box12112_28_gram612_checked : box12112_28_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram612_run (by decide +kernel)

private def box12112_28_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram611_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_28_gram613_run0 : Option (Grid 12) := box12112_28_gram613_run0Rows.map Grid.ofRows
private theorem box12112_28_gram613_run0_eq : (box12112_28_gram611_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_28_gram613_run0 := by decide +kernel

private theorem box12112_28_gram613_run : box12112_28_gram611_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_28_gram613_run0 :=
  box12112_28_gram613_run0_eq

def box12112_28_gram613 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_28_gram613_checked : box12112_28_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram613_run (by decide +kernel)

def box12112_28_gram611 : Tree 12 := .split 2 0x81636132 2 8 (-51324154950002) box12112_28_gram612 box12112_28_gram613
private theorem box12112_28_gram611_checked : box12112_28_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram611_run box12112_28_gram611_left_eq box12112_28_gram611_right_eq box12112_28_gram612_checked box12112_28_gram613_checked

private def box12112_28_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram610_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_28_gram614_run0 : Option (Grid 12) := box12112_28_gram614_run0Rows.map Grid.ofRows
private theorem box12112_28_gram614_run0_eq : (box12112_28_gram610_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_28_gram614_run0 := by decide +kernel

private theorem box12112_28_gram614_run : box12112_28_gram610_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_28_gram614_run0 :=
  box12112_28_gram614_run0_eq

private def box12112_28_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram614_run0 0 0 2 8 (-51324154950002) false).map Grid.toRows)
private def box12112_28_gram614_left : Option (Grid 12) := box12112_28_gram614_leftRows.map Grid.ofRows
private theorem box12112_28_gram614_left_eq : splitChild? row12112Orientation.signs box12112_28_gram614_run0 0 0 2 8 (-51324154950002) false = box12112_28_gram614_left := by decide +kernel

private def box12112_28_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram614_run0 0 0 2 8 (-51324154950002) true).map Grid.toRows)
private def box12112_28_gram614_right : Option (Grid 12) := box12112_28_gram614_rightRows.map Grid.ofRows
private theorem box12112_28_gram614_right_eq : splitChild? row12112Orientation.signs box12112_28_gram614_run0 0 0 2 8 (-51324154950002) true = box12112_28_gram614_right := by decide +kernel

private def box12112_28_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram614_left.bind (run row12112Orientation.signs 13 0x8241843184214321213042989286328682638163618286328132))).map Grid.toRows)
private def box12112_28_gram615_run0 : Option (Grid 12) := box12112_28_gram615_run0Rows.map Grid.ofRows
private theorem box12112_28_gram615_run0_eq : (box12112_28_gram614_left.bind (run row12112Orientation.signs 13 0x8241843184214321213042989286328682638163618286328132)) = box12112_28_gram615_run0 := by decide +kernel

private theorem box12112_28_gram615_run : box12112_28_gram614_left.bind (run row12112Orientation.signs 13 0x8241843184214321213042989286328682638163618286328132) = box12112_28_gram615_run0 :=
  box12112_28_gram615_run0_eq

def box12112_28_gram615 : Tree 12 := .close 13 0x8241843184214321213042989286328682638163618286328132
private theorem box12112_28_gram615_checked : box12112_28_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram614_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram615_run (by decide +kernel)

private def box12112_28_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram614_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram616_run0 : Option (Grid 12) := box12112_28_gram616_run0Rows.map Grid.ofRows
private theorem box12112_28_gram616_run0_eq : (box12112_28_gram614_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram616_run0 := by decide +kernel

private theorem box12112_28_gram616_run : box12112_28_gram614_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram616_run0 :=
  box12112_28_gram616_run0_eq

def box12112_28_gram616 : Tree 12 := .close 1 0x8632
private theorem box12112_28_gram616_checked : box12112_28_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram614_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram616_run (by decide +kernel)

def box12112_28_gram614 : Tree 12 := .split 2 0x86526532 2 8 (-51324154950002) box12112_28_gram615 box12112_28_gram616
private theorem box12112_28_gram614_checked : box12112_28_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram614_run box12112_28_gram614_left_eq box12112_28_gram614_right_eq box12112_28_gram615_checked box12112_28_gram616_checked

def box12112_28_gram610 : Tree 12 := .split 2 0x42102130 3 6 (-2567969841817) box12112_28_gram611 box12112_28_gram614
private theorem box12112_28_gram610_checked : box12112_28_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram608_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram610_run box12112_28_gram610_left_eq box12112_28_gram610_right_eq box12112_28_gram611_checked box12112_28_gram614_checked

def box12112_28_gram608 : Tree 12 := .split 4 0x6130428560828652 2 3 (60399702941129) box12112_28_gram609 box12112_28_gram610
theorem box12112_28_gram608_checked : box12112_28_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram488_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram608_run box12112_28_gram608_left_eq box12112_28_gram608_right_eq box12112_28_gram609_checked box12112_28_gram610_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
