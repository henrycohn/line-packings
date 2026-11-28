module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram69_left.bind (run row21998Orientation.signs 13 0x2153532132102190218592818521913090838531918021808130))).map Grid.toRows)
private def box21998_12_gram70_run0 : Option (Grid 12) := box21998_12_gram70_run0Rows.map Grid.ofRows
private theorem box21998_12_gram70_run0_eq : (box21998_12_gram69_left.bind (run row21998Orientation.signs 13 0x2153532132102190218592818521913090838531918021808130)) = box21998_12_gram70_run0 := by decide +kernel

private theorem box21998_12_gram70_run : box21998_12_gram69_left.bind (run row21998Orientation.signs 13 0x2153532132102190218592818521913090838531918021808130) = box21998_12_gram70_run0 :=
  box21998_12_gram70_run0_eq

private def box21998_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram70_run0 0 0 2 8 (136843061827410) false).map Grid.toRows)
private def box21998_12_gram70_left : Option (Grid 12) := box21998_12_gram70_leftRows.map Grid.ofRows
private theorem box21998_12_gram70_left_eq : splitChild? row21998Orientation.signs box21998_12_gram70_run0 0 0 2 8 (136843061827410) false = box21998_12_gram70_left := by decide +kernel

private def box21998_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram70_run0 0 0 2 8 (136843061827410) true).map Grid.toRows)
private def box21998_12_gram70_right : Option (Grid 12) := box21998_12_gram70_rightRows.map Grid.ofRows
private theorem box21998_12_gram70_right_eq : splitChild? row21998Orientation.signs box21998_12_gram70_run0 0 0 2 8 (136843061827410) true = box21998_12_gram70_right := by decide +kernel

private def box21998_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram70_left.bind (run row21998Orientation.signs 3 0x215353213210))).map Grid.toRows)
private def box21998_12_gram71_run0 : Option (Grid 12) := box21998_12_gram71_run0Rows.map Grid.ofRows
private theorem box21998_12_gram71_run0_eq : (box21998_12_gram70_left.bind (run row21998Orientation.signs 3 0x215353213210)) = box21998_12_gram71_run0 := by decide +kernel

private theorem box21998_12_gram71_run : box21998_12_gram70_left.bind (run row21998Orientation.signs 3 0x215353213210) = box21998_12_gram71_run0 :=
  box21998_12_gram71_run0_eq

private def box21998_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram71_run0 0 0 0 8 (175227187599351) false).map Grid.toRows)
private def box21998_12_gram71_left : Option (Grid 12) := box21998_12_gram71_leftRows.map Grid.ofRows
private theorem box21998_12_gram71_left_eq : splitChild? row21998Orientation.signs box21998_12_gram71_run0 0 0 0 8 (175227187599351) false = box21998_12_gram71_left := by decide +kernel

private def box21998_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram71_run0 0 0 0 8 (175227187599351) true).map Grid.toRows)
private def box21998_12_gram71_right : Option (Grid 12) := box21998_12_gram71_rightRows.map Grid.ofRows
private theorem box21998_12_gram71_right_eq : splitChild? row21998Orientation.signs box21998_12_gram71_run0 0 0 0 8 (175227187599351) true = box21998_12_gram71_right := by decide +kernel

private def box21998_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram71_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_12_gram72_run0 : Option (Grid 12) := box21998_12_gram72_run0Rows.map Grid.ofRows
private theorem box21998_12_gram72_run0_eq : (box21998_12_gram71_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_12_gram72_run0 := by decide +kernel

private theorem box21998_12_gram72_run : box21998_12_gram71_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_12_gram72_run0 :=
  box21998_12_gram72_run0_eq

def box21998_12_gram72 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_12_gram72_checked : box21998_12_gram72.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram72_run (by decide +kernel)

private def box21998_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram71_right.bind (run row21998Orientation.signs 18 0x218521838532813253813281825185318521812032102185853232518531532121808130))).map Grid.toRows)
private def box21998_12_gram73_run0 : Option (Grid 12) := box21998_12_gram73_run0Rows.map Grid.ofRows
private theorem box21998_12_gram73_run0_eq : (box21998_12_gram71_right.bind (run row21998Orientation.signs 18 0x218521838532813253813281825185318521812032102185853232518531532121808130)) = box21998_12_gram73_run0 := by decide +kernel

private theorem box21998_12_gram73_run : box21998_12_gram71_right.bind (run row21998Orientation.signs 18 0x218521838532813253813281825185318521812032102185853232518531532121808130) = box21998_12_gram73_run0 :=
  box21998_12_gram73_run0_eq

def box21998_12_gram73 : Tree 12 := .close 18 0x218521838532813253813281825185318521812032102185853232518531532121808130
private theorem box21998_12_gram73_checked : box21998_12_gram73.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram73_run (by decide +kernel)

def box21998_12_gram71 : Tree 12 := .split 3 0x215353213210 0 8 (175227187599351) box21998_12_gram72 box21998_12_gram73
private theorem box21998_12_gram71_checked : box21998_12_gram71.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram71_run box21998_12_gram71_left_eq box21998_12_gram71_right_eq box21998_12_gram72_checked box21998_12_gram73_checked

private def box21998_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram70_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120))).map Grid.toRows)
private def box21998_12_gram74_run0 : Option (Grid 12) := box21998_12_gram74_run0Rows.map Grid.ofRows
private theorem box21998_12_gram74_run0_eq : (box21998_12_gram70_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120)) = box21998_12_gram74_run0 := by decide +kernel

private theorem box21998_12_gram74_run : box21998_12_gram70_right.bind (run row21998Orientation.signs 8 0x85325381328132518531852121808120) = box21998_12_gram74_run0 :=
  box21998_12_gram74_run0_eq

def box21998_12_gram74 : Tree 12 := .close 8 0x85325381328132518531852121808120
private theorem box21998_12_gram74_checked : box21998_12_gram74.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram74_run (by decide +kernel)

def box21998_12_gram70 : Tree 12 := .split 13 0x2153532132102190218592818521913090838531918021808130 2 8 (136843061827410) box21998_12_gram71 box21998_12_gram74
theorem box21998_12_gram70_checked : box21998_12_gram70.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram70_run box21998_12_gram70_left_eq box21998_12_gram70_right_eq box21998_12_gram71_checked box21998_12_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
