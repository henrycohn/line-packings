module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram643_run : box27686_14_gram642_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram642_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram642_left

private def box27686_14_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram642_left 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram643_left : Option (Grid 12) := box27686_14_gram643_leftRows.map Grid.ofRows
private theorem box27686_14_gram643_left_eq : splitChild? row27686Orientation.signs box27686_14_gram642_left 0 0 1 10 (67499614214712) false = box27686_14_gram643_left := by decide +kernel

private def box27686_14_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram642_left 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram643_right : Option (Grid 12) := box27686_14_gram643_rightRows.map Grid.ofRows
private theorem box27686_14_gram643_right_eq : splitChild? row27686Orientation.signs box27686_14_gram642_left 0 0 1 10 (67499614214712) true = box27686_14_gram643_right := by decide +kernel

private theorem box27686_14_gram644_run : box27686_14_gram643_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram643_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram643_left

private def box27686_14_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram643_left 0 0 3 7 (86900645242856) false).map Grid.toRows)
private def box27686_14_gram644_left : Option (Grid 12) := box27686_14_gram644_leftRows.map Grid.ofRows
private theorem box27686_14_gram644_left_eq : splitChild? row27686Orientation.signs box27686_14_gram643_left 0 0 3 7 (86900645242856) false = box27686_14_gram644_left := by decide +kernel

private def box27686_14_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram643_left 0 0 3 7 (86900645242856) true).map Grid.toRows)
private def box27686_14_gram644_right : Option (Grid 12) := box27686_14_gram644_rightRows.map Grid.ofRows
private theorem box27686_14_gram644_right_eq : splitChild? row27686Orientation.signs box27686_14_gram643_left 0 0 3 7 (86900645242856) true = box27686_14_gram644_right := by decide +kernel

private theorem box27686_14_gram645_run : box27686_14_gram644_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram644_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram644_left

private def box27686_14_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram644_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram645_left : Option (Grid 12) := box27686_14_gram645_leftRows.map Grid.ofRows
private theorem box27686_14_gram645_left_eq : splitChild? row27686Orientation.signs box27686_14_gram644_left 0 0 1 7 (-90676120585679) false = box27686_14_gram645_left := by decide +kernel

private def box27686_14_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram644_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram645_right : Option (Grid 12) := box27686_14_gram645_rightRows.map Grid.ofRows
private theorem box27686_14_gram645_right_eq : splitChild? row27686Orientation.signs box27686_14_gram644_left 0 0 1 7 (-90676120585679) true = box27686_14_gram645_right := by decide +kernel

private def box27686_14_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram645_left.bind (run row27686Orientation.signs 13 0x8273321021303210a27392302130321021303210217332718731))).map Grid.toRows)
private def box27686_14_gram646_run0 : Option (Grid 12) := box27686_14_gram646_run0Rows.map Grid.ofRows
private theorem box27686_14_gram646_run0_eq : (box27686_14_gram645_left.bind (run row27686Orientation.signs 13 0x8273321021303210a27392302130321021303210217332718731)) = box27686_14_gram646_run0 := by decide +kernel

private theorem box27686_14_gram646_run : box27686_14_gram645_left.bind (run row27686Orientation.signs 13 0x8273321021303210a27392302130321021303210217332718731) = box27686_14_gram646_run0 :=
  box27686_14_gram646_run0_eq

private def box27686_14_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram646_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram646_left : Option (Grid 12) := box27686_14_gram646_leftRows.map Grid.ofRows
private theorem box27686_14_gram646_left_eq : splitChild? row27686Orientation.signs box27686_14_gram646_run0 0 0 1 10 (44323107843746) false = box27686_14_gram646_left := by decide +kernel

private def box27686_14_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram646_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram646_right : Option (Grid 12) := box27686_14_gram646_rightRows.map Grid.ofRows
private theorem box27686_14_gram646_right_eq : splitChild? row27686Orientation.signs box27686_14_gram646_run0 0 0 1 10 (44323107843746) true = box27686_14_gram646_right := by decide +kernel

private def box27686_14_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram646_left.bind (run row27686Orientation.signs 6 0x71a881a787a1872182a1a271))).map Grid.toRows)
private def box27686_14_gram647_run0 : Option (Grid 12) := box27686_14_gram647_run0Rows.map Grid.ofRows
private theorem box27686_14_gram647_run0_eq : (box27686_14_gram646_left.bind (run row27686Orientation.signs 6 0x71a881a787a1872182a1a271)) = box27686_14_gram647_run0 := by decide +kernel

private theorem box27686_14_gram647_run : box27686_14_gram646_left.bind (run row27686Orientation.signs 6 0x71a881a787a1872182a1a271) = box27686_14_gram647_run0 :=
  box27686_14_gram647_run0_eq

def box27686_14_gram647 : Tree 12 := .close 6 0x71a881a787a1872182a1a271
private theorem box27686_14_gram647_checked : box27686_14_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram646_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram647_run (by decide +kernel)

private def box27686_14_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram646_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271))).map Grid.toRows)
private def box27686_14_gram648_run0 : Option (Grid 12) := box27686_14_gram648_run0Rows.map Grid.ofRows
private theorem box27686_14_gram648_run0_eq : (box27686_14_gram646_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271)) = box27686_14_gram648_run0 := by decide +kernel

private theorem box27686_14_gram648_run : box27686_14_gram646_right.bind (run row27686Orientation.signs 5 0xa341435154a1a471a271) = box27686_14_gram648_run0 :=
  box27686_14_gram648_run0_eq

private def box27686_14_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram648_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram648_left : Option (Grid 12) := box27686_14_gram648_leftRows.map Grid.ofRows
private theorem box27686_14_gram648_left_eq : splitChild? row27686Orientation.signs box27686_14_gram648_run0 0 0 3 7 (74934844523091) false = box27686_14_gram648_left := by decide +kernel

private def box27686_14_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram648_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram648_right : Option (Grid 12) := box27686_14_gram648_rightRows.map Grid.ofRows
private theorem box27686_14_gram648_right_eq : splitChild? row27686Orientation.signs box27686_14_gram648_run0 0 0 3 7 (74934844523091) true = box27686_14_gram648_right := by decide +kernel

private def box27686_14_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram648_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_14_gram649_run0 : Option (Grid 12) := box27686_14_gram649_run0Rows.map Grid.ofRows
private theorem box27686_14_gram649_run0_eq : (box27686_14_gram648_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_14_gram649_run0 := by decide +kernel

private theorem box27686_14_gram649_run : box27686_14_gram648_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_14_gram649_run0 :=
  box27686_14_gram649_run0_eq

private def box27686_14_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram649_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram649_left : Option (Grid 12) := box27686_14_gram649_leftRows.map Grid.ofRows
private theorem box27686_14_gram649_left_eq : splitChild? row27686Orientation.signs box27686_14_gram649_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram649_left := by decide +kernel

private def box27686_14_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram649_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram649_right : Option (Grid 12) := box27686_14_gram649_rightRows.map Grid.ofRows
private theorem box27686_14_gram649_right_eq : splitChild? row27686Orientation.signs box27686_14_gram649_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram649_right := by decide +kernel

private def box27686_14_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram649_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731))).map Grid.toRows)
private def box27686_14_gram650_run0 : Option (Grid 12) := box27686_14_gram650_run0Rows.map Grid.ofRows
private theorem box27686_14_gram650_run0_eq : (box27686_14_gram649_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731)) = box27686_14_gram650_run0 := by decide +kernel

private theorem box27686_14_gram650_run : box27686_14_gram649_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731) = box27686_14_gram650_run0 :=
  box27686_14_gram650_run0_eq

def box27686_14_gram650 : Tree 12 := .close 5 0x71a881a787a3a3718731
private theorem box27686_14_gram650_checked : box27686_14_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram649_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram650_run (by decide +kernel)

private def box27686_14_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram649_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031))).map Grid.toRows)
private def box27686_14_gram651_run0 : Option (Grid 12) := box27686_14_gram651_run0Rows.map Grid.ofRows
private theorem box27686_14_gram651_run0_eq : (box27686_14_gram649_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031)) = box27686_14_gram651_run0 := by decide +kernel

private theorem box27686_14_gram651_run : box27686_14_gram649_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031) = box27686_14_gram651_run0 :=
  box27686_14_gram651_run0_eq

def box27686_14_gram651 : Tree 12 := .close 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031
private theorem box27686_14_gram651_checked : box27686_14_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram649_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram651_run (by decide +kernel)

def box27686_14_gram649 : Tree 12 := .split 1 0x9173 1 7 (-102264373771162) box27686_14_gram650 box27686_14_gram651
private theorem box27686_14_gram649_checked : box27686_14_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram648_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram649_run box27686_14_gram649_left_eq box27686_14_gram649_right_eq box27686_14_gram650_checked box27686_14_gram651_checked

private def box27686_14_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram648_right.bind (run row27686Orientation.signs 28 0x70a8a098a983a073807387a2983282a1a281a081a271a051a94192318031a3218230213081a78273917380735043a3714371327187317031))).map Grid.toRows)
private def box27686_14_gram652_run0 : Option (Grid 12) := box27686_14_gram652_run0Rows.map Grid.ofRows
private theorem box27686_14_gram652_run0_eq : (box27686_14_gram648_right.bind (run row27686Orientation.signs 28 0x70a8a098a983a073807387a2983282a1a281a081a271a051a94192318031a3218230213081a78273917380735043a3714371327187317031)) = box27686_14_gram652_run0 := by decide +kernel

private theorem box27686_14_gram652_run : box27686_14_gram648_right.bind (run row27686Orientation.signs 28 0x70a8a098a983a073807387a2983282a1a281a081a271a051a94192318031a3218230213081a78273917380735043a3714371327187317031) = box27686_14_gram652_run0 :=
  box27686_14_gram652_run0_eq

def box27686_14_gram652 : Tree 12 := .close 28 0x70a8a098a983a073807387a2983282a1a281a081a271a051a94192318031a3218230213081a78273917380735043a3714371327187317031
private theorem box27686_14_gram652_checked : box27686_14_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram648_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram652_run (by decide +kernel)

def box27686_14_gram648 : Tree 12 := .split 5 0xa341435154a1a471a271 3 7 (74934844523091) box27686_14_gram649 box27686_14_gram652
private theorem box27686_14_gram648_checked : box27686_14_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram646_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram648_run box27686_14_gram648_left_eq box27686_14_gram648_right_eq box27686_14_gram649_checked box27686_14_gram652_checked

def box27686_14_gram646 : Tree 12 := .split 13 0x8273321021303210a27392302130321021303210217332718731 1 10 (44323107843746) box27686_14_gram647 box27686_14_gram648
private theorem box27686_14_gram646_checked : box27686_14_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram645_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram646_run box27686_14_gram646_left_eq box27686_14_gram646_right_eq box27686_14_gram647_checked box27686_14_gram648_checked

private def box27686_14_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram645_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_14_gram653_run0 : Option (Grid 12) := box27686_14_gram653_run0Rows.map Grid.ofRows
private theorem box27686_14_gram653_run0_eq : (box27686_14_gram645_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_14_gram653_run0 := by decide +kernel

private theorem box27686_14_gram653_run : box27686_14_gram645_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_14_gram653_run0 :=
  box27686_14_gram653_run0_eq

private def box27686_14_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram653_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram653_left : Option (Grid 12) := box27686_14_gram653_leftRows.map Grid.ofRows
private theorem box27686_14_gram653_left_eq : splitChild? row27686Orientation.signs box27686_14_gram653_run0 0 0 1 10 (44323107843746) false = box27686_14_gram653_left := by decide +kernel

private def box27686_14_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram653_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram653_right : Option (Grid 12) := box27686_14_gram653_rightRows.map Grid.ofRows
private theorem box27686_14_gram653_right_eq : splitChild? row27686Orientation.signs box27686_14_gram653_run0 0 0 1 10 (44323107843746) true = box27686_14_gram653_right := by decide +kernel

private def box27686_14_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram653_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram654_run0 : Option (Grid 12) := box27686_14_gram654_run0Rows.map Grid.ofRows
private theorem box27686_14_gram654_run0_eq : (box27686_14_gram653_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_14_gram654_run0 := by decide +kernel

private theorem box27686_14_gram654_run : box27686_14_gram653_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_14_gram654_run0 :=
  box27686_14_gram654_run0_eq

def box27686_14_gram654 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_14_gram654_checked : box27686_14_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram654_run (by decide +kernel)

private def box27686_14_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram653_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram655_run0 : Option (Grid 12) := box27686_14_gram655_run0Rows.map Grid.ofRows
private theorem box27686_14_gram655_run0_eq : (box27686_14_gram653_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_14_gram655_run0 := by decide +kernel

private theorem box27686_14_gram655_run : box27686_14_gram653_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_14_gram655_run0 :=
  box27686_14_gram655_run0_eq

def box27686_14_gram655 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_14_gram655_checked : box27686_14_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram653_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram655_run (by decide +kernel)

def box27686_14_gram653 : Tree 12 := .split 2 0x84717031 1 10 (44323107843746) box27686_14_gram654 box27686_14_gram655
private theorem box27686_14_gram653_checked : box27686_14_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram645_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram653_run box27686_14_gram653_left_eq box27686_14_gram653_right_eq box27686_14_gram654_checked box27686_14_gram655_checked

def box27686_14_gram645 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram646 box27686_14_gram653
private theorem box27686_14_gram645_checked : box27686_14_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram644_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram645_run box27686_14_gram645_left_eq box27686_14_gram645_right_eq box27686_14_gram646_checked box27686_14_gram653_checked

private def box27686_14_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram644_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271))).map Grid.toRows)
private def box27686_14_gram656_run0 : Option (Grid 12) := box27686_14_gram656_run0Rows.map Grid.ofRows
private theorem box27686_14_gram656_run0_eq : (box27686_14_gram644_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271)) = box27686_14_gram656_run0 := by decide +kernel

private theorem box27686_14_gram656_run : box27686_14_gram644_right.bind (run row27686Orientation.signs 7 0xa273827332102130321021303271) = box27686_14_gram656_run0 :=
  box27686_14_gram656_run0_eq

private def box27686_14_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram656_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram656_left : Option (Grid 12) := box27686_14_gram656_leftRows.map Grid.ofRows
private theorem box27686_14_gram656_left_eq : splitChild? row27686Orientation.signs box27686_14_gram656_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram656_left := by decide +kernel

private def box27686_14_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram656_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram656_right : Option (Grid 12) := box27686_14_gram656_rightRows.map Grid.ofRows
private theorem box27686_14_gram656_right_eq : splitChild? row27686Orientation.signs box27686_14_gram656_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram656_right := by decide +kernel

private def box27686_14_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram656_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731))).map Grid.toRows)
private def box27686_14_gram657_run0 : Option (Grid 12) := box27686_14_gram657_run0Rows.map Grid.ofRows
private theorem box27686_14_gram657_run0_eq : (box27686_14_gram656_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731)) = box27686_14_gram657_run0 := by decide +kernel

private theorem box27686_14_gram657_run : box27686_14_gram656_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731) = box27686_14_gram657_run0 :=
  box27686_14_gram657_run0_eq

def box27686_14_gram657 : Tree 12 := .close 4 0x81a7a18787a18731
private theorem box27686_14_gram657_checked : box27686_14_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram656_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram657_run (by decide +kernel)

private def box27686_14_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram656_right.bind (run row27686Orientation.signs 8 0x71a881a7a18787a1872182a1a2718731))).map Grid.toRows)
private def box27686_14_gram658_run0 : Option (Grid 12) := box27686_14_gram658_run0Rows.map Grid.ofRows
private theorem box27686_14_gram658_run0_eq : (box27686_14_gram656_right.bind (run row27686Orientation.signs 8 0x71a881a7a18787a1872182a1a2718731)) = box27686_14_gram658_run0 := by decide +kernel

private theorem box27686_14_gram658_run : box27686_14_gram656_right.bind (run row27686Orientation.signs 8 0x71a881a7a18787a1872182a1a2718731) = box27686_14_gram658_run0 :=
  box27686_14_gram658_run0_eq

def box27686_14_gram658 : Tree 12 := .close 8 0x71a881a7a18787a1872182a1a2718731
private theorem box27686_14_gram658_checked : box27686_14_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram656_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram658_run (by decide +kernel)

def box27686_14_gram656 : Tree 12 := .split 7 0xa273827332102130321021303271 1 7 (-90676120585679) box27686_14_gram657 box27686_14_gram658
private theorem box27686_14_gram656_checked : box27686_14_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram644_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram656_run box27686_14_gram656_left_eq box27686_14_gram656_right_eq box27686_14_gram657_checked box27686_14_gram658_checked

def box27686_14_gram644 : Tree 12 := .split 0 0x0 3 7 (86900645242856) box27686_14_gram645 box27686_14_gram656
private theorem box27686_14_gram644_checked : box27686_14_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram644_run box27686_14_gram644_left_eq box27686_14_gram644_right_eq box27686_14_gram645_checked box27686_14_gram656_checked

private theorem box27686_14_gram659_run : box27686_14_gram643_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram643_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram643_right

private def box27686_14_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram643_right 0 0 3 7 (86900645242856) false).map Grid.toRows)
private def box27686_14_gram659_left : Option (Grid 12) := box27686_14_gram659_leftRows.map Grid.ofRows
private theorem box27686_14_gram659_left_eq : splitChild? row27686Orientation.signs box27686_14_gram643_right 0 0 3 7 (86900645242856) false = box27686_14_gram659_left := by decide +kernel

private def box27686_14_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram643_right 0 0 3 7 (86900645242856) true).map Grid.toRows)
private def box27686_14_gram659_right : Option (Grid 12) := box27686_14_gram659_rightRows.map Grid.ofRows
private theorem box27686_14_gram659_right_eq : splitChild? row27686Orientation.signs box27686_14_gram643_right 0 0 3 7 (86900645242856) true = box27686_14_gram659_right := by decide +kernel

private theorem box27686_14_gram660_run : box27686_14_gram659_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram659_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram659_left

private def box27686_14_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram659_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram660_left : Option (Grid 12) := box27686_14_gram660_leftRows.map Grid.ofRows
private theorem box27686_14_gram660_left_eq : splitChild? row27686Orientation.signs box27686_14_gram659_left 0 0 1 7 (-90676120585679) false = box27686_14_gram660_left := by decide +kernel

private def box27686_14_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram659_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram660_right : Option (Grid 12) := box27686_14_gram660_rightRows.map Grid.ofRows
private theorem box27686_14_gram660_right_eq : splitChild? row27686Orientation.signs box27686_14_gram659_left 0 0 1 7 (-90676120585679) true = box27686_14_gram660_right := by decide +kernel

private def box27686_14_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram660_left.bind (run row27686Orientation.signs 10 0x3210213032102130a97443713271973187317031))).map Grid.toRows)
private def box27686_14_gram661_run0 : Option (Grid 12) := box27686_14_gram661_run0Rows.map Grid.ofRows
private theorem box27686_14_gram661_run0_eq : (box27686_14_gram660_left.bind (run row27686Orientation.signs 10 0x3210213032102130a97443713271973187317031)) = box27686_14_gram661_run0 := by decide +kernel

private theorem box27686_14_gram661_run : box27686_14_gram660_left.bind (run row27686Orientation.signs 10 0x3210213032102130a97443713271973187317031) = box27686_14_gram661_run0 :=
  box27686_14_gram661_run0_eq

private def box27686_14_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram661_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram661_left : Option (Grid 12) := box27686_14_gram661_leftRows.map Grid.ofRows
private theorem box27686_14_gram661_left_eq : splitChild? row27686Orientation.signs box27686_14_gram661_run0 0 0 1 10 (90676120585678) false = box27686_14_gram661_left := by decide +kernel

private def box27686_14_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram661_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram661_right : Option (Grid 12) := box27686_14_gram661_rightRows.map Grid.ofRows
private theorem box27686_14_gram661_right_eq : splitChild? row27686Orientation.signs box27686_14_gram661_run0 0 0 1 10 (90676120585678) true = box27686_14_gram661_right := by decide +kernel

private def box27686_14_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram661_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_14_gram662_run0 : Option (Grid 12) := box27686_14_gram662_run0Rows.map Grid.ofRows
private theorem box27686_14_gram662_run0_eq : (box27686_14_gram661_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471)) = box27686_14_gram662_run0 := by decide +kernel

private theorem box27686_14_gram662_run : box27686_14_gram661_left.bind (run row27686Orientation.signs 8 0xa3414351a051a941507375a154a1a471) = box27686_14_gram662_run0 :=
  box27686_14_gram662_run0_eq

private def box27686_14_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram662_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram662_left : Option (Grid 12) := box27686_14_gram662_leftRows.map Grid.ofRows
private theorem box27686_14_gram662_left_eq : splitChild? row27686Orientation.signs box27686_14_gram662_run0 0 0 3 7 (74934844523091) false = box27686_14_gram662_left := by decide +kernel

private def box27686_14_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram662_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram662_right : Option (Grid 12) := box27686_14_gram662_rightRows.map Grid.ofRows
private theorem box27686_14_gram662_right_eq : splitChild? row27686Orientation.signs box27686_14_gram662_run0 0 0 3 7 (74934844523091) true = box27686_14_gram662_right := by decide +kernel

private def box27686_14_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram662_left.bind (run row27686Orientation.signs 17 0xa18484a1a48184a0849084938073984084a787a38493a073a3414031807343717031))).map Grid.toRows)
private def box27686_14_gram663_run0 : Option (Grid 12) := box27686_14_gram663_run0Rows.map Grid.ofRows
private theorem box27686_14_gram663_run0_eq : (box27686_14_gram662_left.bind (run row27686Orientation.signs 17 0xa18484a1a48184a0849084938073984084a787a38493a073a3414031807343717031)) = box27686_14_gram663_run0 := by decide +kernel

private theorem box27686_14_gram663_run : box27686_14_gram662_left.bind (run row27686Orientation.signs 17 0xa18484a1a48184a0849084938073984084a787a38493a073a3414031807343717031) = box27686_14_gram663_run0 :=
  box27686_14_gram663_run0_eq

def box27686_14_gram663 : Tree 12 := .close 17 0xa18484a1a48184a0849084938073984084a787a38493a073a3414031807343717031
private theorem box27686_14_gram663_checked : box27686_14_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram663_run (by decide +kernel)

private def box27686_14_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram662_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031))).map Grid.toRows)
private def box27686_14_gram664_run0 : Option (Grid 12) := box27686_14_gram664_run0Rows.map Grid.ofRows
private theorem box27686_14_gram664_run0_eq : (box27686_14_gram662_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031)) = box27686_14_gram664_run0 := by decide +kernel

private theorem box27686_14_gram664_run : box27686_14_gram662_right.bind (run row27686Orientation.signs 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031) = box27686_14_gram664_run0 :=
  box27686_14_gram664_run0_eq

def box27686_14_gram664 : Tree 12 := .close 14 0x90a8a983807387a1a32187a0a94098302130a273a073807332717031
private theorem box27686_14_gram664_checked : box27686_14_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram664_run (by decide +kernel)

def box27686_14_gram662 : Tree 12 := .split 8 0xa3414351a051a941507375a154a1a471 3 7 (74934844523091) box27686_14_gram663 box27686_14_gram664
private theorem box27686_14_gram662_checked : box27686_14_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram661_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram662_run box27686_14_gram662_left_eq box27686_14_gram662_right_eq box27686_14_gram663_checked box27686_14_gram664_checked

private def box27686_14_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram661_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_14_gram665_run0 : Option (Grid 12) := box27686_14_gram665_run0Rows.map Grid.ofRows
private theorem box27686_14_gram665_run0_eq : (box27686_14_gram661_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_14_gram665_run0 := by decide +kernel

private theorem box27686_14_gram665_run : box27686_14_gram661_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_14_gram665_run0 :=
  box27686_14_gram665_run0_eq

private def box27686_14_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram665_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram665_left : Option (Grid 12) := box27686_14_gram665_leftRows.map Grid.ofRows
private theorem box27686_14_gram665_left_eq : splitChild? row27686Orientation.signs box27686_14_gram665_run0 0 0 3 7 (74934844523091) false = box27686_14_gram665_left := by decide +kernel

private def box27686_14_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram665_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram665_right : Option (Grid 12) := box27686_14_gram665_rightRows.map Grid.ofRows
private theorem box27686_14_gram665_right_eq : splitChild? row27686Orientation.signs box27686_14_gram665_run0 0 0 3 7 (74934844523091) true = box27686_14_gram665_right := by decide +kernel

private def box27686_14_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram665_left.bind (run row27686Orientation.signs 26 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a94098308073a34187a09173a073807343717031))).map Grid.toRows)
private def box27686_14_gram666_run0 : Option (Grid 12) := box27686_14_gram666_run0Rows.map Grid.ofRows
private theorem box27686_14_gram666_run0_eq : (box27686_14_gram665_left.bind (run row27686Orientation.signs 26 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a94098308073a34187a09173a073807343717031)) = box27686_14_gram666_run0 := by decide +kernel

private theorem box27686_14_gram666_run : box27686_14_gram665_left.bind (run row27686Orientation.signs 26 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a94098308073a34187a09173a073807343717031) = box27686_14_gram666_run0 :=
  box27686_14_gram666_run0_eq

def box27686_14_gram666 : Tree 12 := .close 26 0x9174978387a187a0a0848493807398a087a084a0984084a78493a983807387a0a94098308073a34187a09173a073807343717031
private theorem box27686_14_gram666_checked : box27686_14_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram666_run (by decide +kernel)

private def box27686_14_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram665_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031))).map Grid.toRows)
private def box27686_14_gram667_run0 : Option (Grid 12) := box27686_14_gram667_run0Rows.map Grid.ofRows
private theorem box27686_14_gram667_run0_eq : (box27686_14_gram665_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031)) = box27686_14_gram667_run0 := by decide +kernel

private theorem box27686_14_gram667_run : box27686_14_gram665_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031) = box27686_14_gram667_run0 :=
  box27686_14_gram667_run0_eq

def box27686_14_gram667 : Tree 12 := .close 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031
private theorem box27686_14_gram667_checked : box27686_14_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram667_run (by decide +kernel)

def box27686_14_gram665 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (74934844523091) box27686_14_gram666 box27686_14_gram667
private theorem box27686_14_gram665_checked : box27686_14_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram665_run box27686_14_gram665_left_eq box27686_14_gram665_right_eq box27686_14_gram666_checked box27686_14_gram667_checked

def box27686_14_gram661 : Tree 12 := .split 10 0x3210213032102130a97443713271973187317031 1 10 (90676120585678) box27686_14_gram662 box27686_14_gram665
private theorem box27686_14_gram661_checked : box27686_14_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram660_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram661_run box27686_14_gram661_left_eq box27686_14_gram661_right_eq box27686_14_gram662_checked box27686_14_gram665_checked

private def box27686_14_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram660_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram668_run0 : Option (Grid 12) := box27686_14_gram668_run0Rows.map Grid.ofRows
private theorem box27686_14_gram668_run0_eq : (box27686_14_gram660_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram668_run0 := by decide +kernel

private theorem box27686_14_gram668_run : box27686_14_gram660_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram668_run0 :=
  box27686_14_gram668_run0_eq

private def box27686_14_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram668_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram668_left : Option (Grid 12) := box27686_14_gram668_leftRows.map Grid.ofRows
private theorem box27686_14_gram668_left_eq : splitChild? row27686Orientation.signs box27686_14_gram668_run0 0 0 1 10 (90676120585678) false = box27686_14_gram668_left := by decide +kernel

private def box27686_14_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram668_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram668_right : Option (Grid 12) := box27686_14_gram668_rightRows.map Grid.ofRows
private theorem box27686_14_gram668_right_eq : splitChild? row27686Orientation.signs box27686_14_gram668_run0 0 0 1 10 (90676120585678) true = box27686_14_gram668_right := by decide +kernel

private def box27686_14_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram668_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_14_gram669_run0 : Option (Grid 12) := box27686_14_gram669_run0Rows.map Grid.ofRows
private theorem box27686_14_gram669_run0_eq : (box27686_14_gram668_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_14_gram669_run0 := by decide +kernel

private theorem box27686_14_gram669_run : box27686_14_gram668_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_14_gram669_run0 :=
  box27686_14_gram669_run0_eq

private def box27686_14_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram669_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram669_left : Option (Grid 12) := box27686_14_gram669_leftRows.map Grid.ofRows
private theorem box27686_14_gram669_left_eq : splitChild? row27686Orientation.signs box27686_14_gram669_run0 0 0 3 7 (74934844523091) false = box27686_14_gram669_left := by decide +kernel

private def box27686_14_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram669_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram669_right : Option (Grid 12) := box27686_14_gram669_rightRows.map Grid.ofRows
private theorem box27686_14_gram669_right_eq : splitChild? row27686Orientation.signs box27686_14_gram669_run0 0 0 3 7 (74934844523091) true = box27686_14_gram669_right := by decide +kernel

private def box27686_14_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram669_left.bind (run row27686Orientation.signs 15 0x874184a0849098308173a073807387a1a341403187a38493a37143717031))).map Grid.toRows)
private def box27686_14_gram670_run0 : Option (Grid 12) := box27686_14_gram670_run0Rows.map Grid.ofRows
private theorem box27686_14_gram670_run0_eq : (box27686_14_gram669_left.bind (run row27686Orientation.signs 15 0x874184a0849098308173a073807387a1a341403187a38493a37143717031)) = box27686_14_gram670_run0 := by decide +kernel

private theorem box27686_14_gram670_run : box27686_14_gram669_left.bind (run row27686Orientation.signs 15 0x874184a0849098308173a073807387a1a341403187a38493a37143717031) = box27686_14_gram670_run0 :=
  box27686_14_gram670_run0_eq

def box27686_14_gram670 : Tree 12 := .close 15 0x874184a0849098308173a073807387a1a341403187a38493a37143717031
private theorem box27686_14_gram670_checked : box27686_14_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram669_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram670_run (by decide +kernel)

private def box27686_14_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram669_right.bind (run row27686Orientation.signs 12 0x87418490983084a78173807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_14_gram671_run0 : Option (Grid 12) := box27686_14_gram671_run0Rows.map Grid.ofRows
private theorem box27686_14_gram671_run0_eq : (box27686_14_gram669_right.bind (run row27686Orientation.signs 12 0x87418490983084a78173807387a1403187a3a37143717031)) = box27686_14_gram671_run0 := by decide +kernel

private theorem box27686_14_gram671_run : box27686_14_gram669_right.bind (run row27686Orientation.signs 12 0x87418490983084a78173807387a1403187a3a37143717031) = box27686_14_gram671_run0 :=
  box27686_14_gram671_run0_eq

def box27686_14_gram671 : Tree 12 := .close 12 0x87418490983084a78173807387a1403187a3a37143717031
private theorem box27686_14_gram671_checked : box27686_14_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram669_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram671_run (by decide +kernel)

def box27686_14_gram669 : Tree 12 := .split 3 0x435154a1a471 3 7 (74934844523091) box27686_14_gram670 box27686_14_gram671
private theorem box27686_14_gram669_checked : box27686_14_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram668_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram669_run box27686_14_gram669_left_eq box27686_14_gram669_right_eq box27686_14_gram670_checked box27686_14_gram671_checked

private def box27686_14_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram668_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_14_gram672_run0 : Option (Grid 12) := box27686_14_gram672_run0Rows.map Grid.ofRows
private theorem box27686_14_gram672_run0_eq : (box27686_14_gram668_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_14_gram672_run0 := by decide +kernel

private theorem box27686_14_gram672_run : box27686_14_gram668_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_14_gram672_run0 :=
  box27686_14_gram672_run0_eq

private def box27686_14_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram672_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram672_left : Option (Grid 12) := box27686_14_gram672_leftRows.map Grid.ofRows
private theorem box27686_14_gram672_left_eq : splitChild? row27686Orientation.signs box27686_14_gram672_run0 0 0 3 7 (74934844523091) false = box27686_14_gram672_left := by decide +kernel

private def box27686_14_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram672_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram672_right : Option (Grid 12) := box27686_14_gram672_rightRows.map Grid.ofRows
private theorem box27686_14_gram672_right_eq : splitChild? row27686Orientation.signs box27686_14_gram672_run0 0 0 3 7 (74934844523091) true = box27686_14_gram672_right := by decide +kernel

private def box27686_14_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram672_left.bind (run row27686Orientation.signs 21 0x87a1874184908190981091749783874184a0849098308493807387a187a3a073a3414031a37143717031))).map Grid.toRows)
private def box27686_14_gram673_run0 : Option (Grid 12) := box27686_14_gram673_run0Rows.map Grid.ofRows
private theorem box27686_14_gram673_run0_eq : (box27686_14_gram672_left.bind (run row27686Orientation.signs 21 0x87a1874184908190981091749783874184a0849098308493807387a187a3a073a3414031a37143717031)) = box27686_14_gram673_run0 := by decide +kernel

private theorem box27686_14_gram673_run : box27686_14_gram672_left.bind (run row27686Orientation.signs 21 0x87a1874184908190981091749783874184a0849098308493807387a187a3a073a3414031a37143717031) = box27686_14_gram673_run0 :=
  box27686_14_gram673_run0_eq

def box27686_14_gram673 : Tree 12 := .close 21 0x87a1874184908190981091749783874184a0849098308493807387a187a3a073a3414031a37143717031
private theorem box27686_14_gram673_checked : box27686_14_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram672_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram673_run (by decide +kernel)

private def box27686_14_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram672_right.bind (run row27686Orientation.signs 3 0x403143719731))).map Grid.toRows)
private def box27686_14_gram674_run0 : Option (Grid 12) := box27686_14_gram674_run0Rows.map Grid.ofRows
private theorem box27686_14_gram674_run0_eq : (box27686_14_gram672_right.bind (run row27686Orientation.signs 3 0x403143719731)) = box27686_14_gram674_run0 := by decide +kernel

private theorem box27686_14_gram674_run : box27686_14_gram672_right.bind (run row27686Orientation.signs 3 0x403143719731) = box27686_14_gram674_run0 :=
  box27686_14_gram674_run0_eq

private def box27686_14_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram674_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram674_left : Option (Grid 12) := box27686_14_gram674_leftRows.map Grid.ofRows
private theorem box27686_14_gram674_left_eq : splitChild? row27686Orientation.signs box27686_14_gram674_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram674_left := by decide +kernel

private def box27686_14_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram674_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram674_right : Option (Grid 12) := box27686_14_gram674_rightRows.map Grid.ofRows
private theorem box27686_14_gram674_right_eq : splitChild? row27686Orientation.signs box27686_14_gram674_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram674_right := by decide +kernel

private def box27686_14_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram674_left.bind (run row27686Orientation.signs 14 0x81748493817387a1984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_14_gram675_run0 : Option (Grid 12) := box27686_14_gram675_run0Rows.map Grid.ofRows
private theorem box27686_14_gram675_run0_eq : (box27686_14_gram674_left.bind (run row27686Orientation.signs 14 0x81748493817387a1984084a787a384938073a471a371437187317031)) = box27686_14_gram675_run0 := by decide +kernel

private theorem box27686_14_gram675_run : box27686_14_gram674_left.bind (run row27686Orientation.signs 14 0x81748493817387a1984084a787a384938073a471a371437187317031) = box27686_14_gram675_run0 :=
  box27686_14_gram675_run0_eq

def box27686_14_gram675 : Tree 12 := .close 14 0x81748493817387a1984084a787a384938073a471a371437187317031
private theorem box27686_14_gram675_checked : box27686_14_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram675_run (by decide +kernel)

private def box27686_14_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram674_right.bind (run row27686Orientation.signs 16 0x40a880a48493807387a198714031974084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_14_gram676_run0 : Option (Grid 12) := box27686_14_gram676_run0Rows.map Grid.ofRows
private theorem box27686_14_gram676_run0_eq : (box27686_14_gram674_right.bind (run row27686Orientation.signs 16 0x40a880a48493807387a198714031974084a787a3a0739143a471a37143717031)) = box27686_14_gram676_run0 := by decide +kernel

private theorem box27686_14_gram676_run : box27686_14_gram674_right.bind (run row27686Orientation.signs 16 0x40a880a48493807387a198714031974084a787a3a0739143a471a37143717031) = box27686_14_gram676_run0 :=
  box27686_14_gram676_run0_eq

def box27686_14_gram676 : Tree 12 := .close 16 0x40a880a48493807387a198714031974084a787a3a0739143a471a37143717031
private theorem box27686_14_gram676_checked : box27686_14_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram676_run (by decide +kernel)

def box27686_14_gram674 : Tree 12 := .split 3 0x403143719731 1 7 (-79087867400196) box27686_14_gram675 box27686_14_gram676
private theorem box27686_14_gram674_checked : box27686_14_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram674_run box27686_14_gram674_left_eq box27686_14_gram674_right_eq box27686_14_gram675_checked box27686_14_gram676_checked

def box27686_14_gram672 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (74934844523091) box27686_14_gram673 box27686_14_gram674
private theorem box27686_14_gram672_checked : box27686_14_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram672_run box27686_14_gram672_left_eq box27686_14_gram672_right_eq box27686_14_gram673_checked box27686_14_gram674_checked

def box27686_14_gram668 : Tree 12 := .split 1 0x7031 1 10 (90676120585678) box27686_14_gram669 box27686_14_gram672
private theorem box27686_14_gram668_checked : box27686_14_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram668_run box27686_14_gram668_left_eq box27686_14_gram668_right_eq box27686_14_gram669_checked box27686_14_gram672_checked

def box27686_14_gram660 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram661 box27686_14_gram668
private theorem box27686_14_gram660_checked : box27686_14_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram660_run box27686_14_gram660_left_eq box27686_14_gram660_right_eq box27686_14_gram661_checked box27686_14_gram668_checked

private def box27686_14_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram659_right.bind (run row27686Orientation.signs 8 0x3210a273213032102130321021733271))).map Grid.toRows)
private def box27686_14_gram677_run0 : Option (Grid 12) := box27686_14_gram677_run0Rows.map Grid.ofRows
private theorem box27686_14_gram677_run0_eq : (box27686_14_gram659_right.bind (run row27686Orientation.signs 8 0x3210a273213032102130321021733271)) = box27686_14_gram677_run0 := by decide +kernel

private theorem box27686_14_gram677_run : box27686_14_gram659_right.bind (run row27686Orientation.signs 8 0x3210a273213032102130321021733271) = box27686_14_gram677_run0 :=
  box27686_14_gram677_run0_eq

private def box27686_14_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram677_run0 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram677_left : Option (Grid 12) := box27686_14_gram677_leftRows.map Grid.ofRows
private theorem box27686_14_gram677_left_eq : splitChild? row27686Orientation.signs box27686_14_gram677_run0 0 0 1 7 (-90676120585679) false = box27686_14_gram677_left := by decide +kernel

private def box27686_14_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram677_run0 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram677_right : Option (Grid 12) := box27686_14_gram677_rightRows.map Grid.ofRows
private theorem box27686_14_gram677_right_eq : splitChild? row27686Orientation.signs box27686_14_gram677_run0 0 0 1 7 (-90676120585679) true = box27686_14_gram677_right := by decide +kernel

private def box27686_14_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram677_left.bind (run row27686Orientation.signs 32 0x90a890a4a983a073807387a2a38282a1a471a271a321732198a0a490a94021303210a9838273a073713270327031a321732187a021303210a271a051a94198308230213032102173a0738073507375a1a471a37132717031))).map Grid.toRows)
private def box27686_14_gram678_run0 : Option (Grid 12) := box27686_14_gram678_run0Rows.map Grid.ofRows
private theorem box27686_14_gram678_run0_eq : (box27686_14_gram677_left.bind (run row27686Orientation.signs 32 0x90a890a4a983a073807387a2a38282a1a471a271a321732198a0a490a94021303210a9838273a073713270327031a321732187a021303210a271a051a94198308230213032102173a0738073507375a1a471a37132717031)) = box27686_14_gram678_run0 := by decide +kernel

private def box27686_14_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram678_run0.bind (run row27686Orientation.signs 12 0x90a890a4a983a073807387a2a38282a1a471a271a3217321))).map Grid.toRows)
private def box27686_14_gram678_run32 : Option (Grid 12) := box27686_14_gram678_run32Rows.map Grid.ofRows
private theorem box27686_14_gram678_run32_eq : (box27686_14_gram678_run0.bind (run row27686Orientation.signs 12 0x90a890a4a983a073807387a2a38282a1a471a271a3217321)) = box27686_14_gram678_run32 := by decide +kernel

private theorem box27686_14_gram678_run : box27686_14_gram677_left.bind (run row27686Orientation.signs 44 0x90a890a4a983a073807387a2a38282a1a471a271a321732198a0a490a94021303210a9838273a073713270327031a321732187a021303210a271a051a94198308230213032102173a0738073507375a1a471a37132717031) = box27686_14_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x90a890a4a983a073807387a2a38282a1a471a271a321732198a0a490a94021303210a9838273a073713270327031a321732187a021303210a271a051a94198308230213032102173a0738073507375a1a471a37132717031 box27686_14_gram678_run0_eq (box27686_14_gram678_run32_eq)

def box27686_14_gram678 : Tree 12 := .close 44 0x90a890a4a983a073807387a2a38282a1a471a271a321732198a0a490a94021303210a9838273a073713270327031a321732187a021303210a271a051a94198308230213032102173a0738073507375a1a471a37132717031
private theorem box27686_14_gram678_checked : box27686_14_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram678_run (by decide +kernel)

private def box27686_14_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram677_right.bind (run row27686Orientation.signs 4 0x8073847187317031))).map Grid.toRows)
private def box27686_14_gram679_run0 : Option (Grid 12) := box27686_14_gram679_run0Rows.map Grid.ofRows
private theorem box27686_14_gram679_run0_eq : (box27686_14_gram677_right.bind (run row27686Orientation.signs 4 0x8073847187317031)) = box27686_14_gram679_run0 := by decide +kernel

private theorem box27686_14_gram679_run : box27686_14_gram677_right.bind (run row27686Orientation.signs 4 0x8073847187317031) = box27686_14_gram679_run0 :=
  box27686_14_gram679_run0_eq

private def box27686_14_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram679_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram679_left : Option (Grid 12) := box27686_14_gram679_leftRows.map Grid.ofRows
private theorem box27686_14_gram679_left_eq : splitChild? row27686Orientation.signs box27686_14_gram679_run0 0 0 1 10 (90676120585678) false = box27686_14_gram679_left := by decide +kernel

private def box27686_14_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram679_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram679_right : Option (Grid 12) := box27686_14_gram679_rightRows.map Grid.ofRows
private theorem box27686_14_gram679_right_eq : splitChild? row27686Orientation.signs box27686_14_gram679_run0 0 0 1 10 (90676120585678) true = box27686_14_gram679_right := by decide +kernel

private def box27686_14_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram679_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271))).map Grid.toRows)
private def box27686_14_gram680_run0 : Option (Grid 12) := box27686_14_gram680_run0Rows.map Grid.ofRows
private theorem box27686_14_gram680_run0_eq : (box27686_14_gram679_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271)) = box27686_14_gram680_run0 := by decide +kernel

private theorem box27686_14_gram680_run : box27686_14_gram679_left.bind (run row27686Orientation.signs 11 0x4351a051a941a321984084a7507375a154a1a471a271) = box27686_14_gram680_run0 :=
  box27686_14_gram680_run0_eq

private def box27686_14_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram680_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram680_left : Option (Grid 12) := box27686_14_gram680_leftRows.map Grid.ofRows
private theorem box27686_14_gram680_left_eq : splitChild? row27686Orientation.signs box27686_14_gram680_run0 0 0 3 7 (98866445962621) false = box27686_14_gram680_left := by decide +kernel

private def box27686_14_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram680_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram680_right : Option (Grid 12) := box27686_14_gram680_rightRows.map Grid.ofRows
private theorem box27686_14_gram680_right_eq : splitChild? row27686Orientation.signs box27686_14_gram680_run0 0 0 3 7 (98866445962621) true = box27686_14_gram680_right := by decide +kernel

private def box27686_14_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram680_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a9409840a983807387a282a14031984084938273a073a37143717031))).map Grid.toRows)
private def box27686_14_gram681_run0 : Option (Grid 12) := box27686_14_gram681_run0Rows.map Grid.ofRows
private theorem box27686_14_gram681_run0_eq : (box27686_14_gram680_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a9409840a983807387a282a14031984084938273a073a37143717031)) = box27686_14_gram681_run0 := by decide +kernel

private theorem box27686_14_gram681_run : box27686_14_gram680_left.bind (run row27686Orientation.signs 20 0x81748493817387a198a084a0a9409840a983807387a282a14031984084938273a073a37143717031) = box27686_14_gram681_run0 :=
  box27686_14_gram681_run0_eq

def box27686_14_gram681 : Tree 12 := .close 20 0x81748493817387a198a084a0a9409840a983807387a282a14031984084938273a073a37143717031
private theorem box27686_14_gram681_checked : box27686_14_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram681_run (by decide +kernel)

private def box27686_14_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram680_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031))).map Grid.toRows)
private def box27686_14_gram682_run0 : Option (Grid 12) := box27686_14_gram682_run0Rows.map Grid.ofRows
private theorem box27686_14_gram682_run0_eq : (box27686_14_gram680_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031)) = box27686_14_gram682_run0 := by decide +kernel

private theorem box27686_14_gram682_run : box27686_14_gram680_right.bind (run row27686Orientation.signs 13 0x8174817387a187a084a0849098408493a0738073a37143717031) = box27686_14_gram682_run0 :=
  box27686_14_gram682_run0_eq

def box27686_14_gram682 : Tree 12 := .close 13 0x8174817387a187a084a0849098408493a0738073a37143717031
private theorem box27686_14_gram682_checked : box27686_14_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram682_run (by decide +kernel)

def box27686_14_gram680 : Tree 12 := .split 11 0x4351a051a941a321984084a7507375a154a1a471a271 3 7 (98866445962621) box27686_14_gram681 box27686_14_gram682
private theorem box27686_14_gram680_checked : box27686_14_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram680_run box27686_14_gram680_left_eq box27686_14_gram680_right_eq box27686_14_gram681_checked box27686_14_gram682_checked

private def box27686_14_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram679_right.bind (run row27686Orientation.signs 8 0x4351a051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_14_gram683_run0 : Option (Grid 12) := box27686_14_gram683_run0Rows.map Grid.ofRows
private theorem box27686_14_gram683_run0_eq : (box27686_14_gram679_right.bind (run row27686Orientation.signs 8 0x4351a051a94184a7507375a154a1a471)) = box27686_14_gram683_run0 := by decide +kernel

private theorem box27686_14_gram683_run : box27686_14_gram679_right.bind (run row27686Orientation.signs 8 0x4351a051a94184a7507375a154a1a471) = box27686_14_gram683_run0 :=
  box27686_14_gram683_run0_eq

private def box27686_14_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram683_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram683_left : Option (Grid 12) := box27686_14_gram683_leftRows.map Grid.ofRows
private theorem box27686_14_gram683_left_eq : splitChild? row27686Orientation.signs box27686_14_gram683_run0 0 0 3 7 (98866445962621) false = box27686_14_gram683_left := by decide +kernel

private def box27686_14_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram683_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram683_right : Option (Grid 12) := box27686_14_gram683_rightRows.map Grid.ofRows
private theorem box27686_14_gram683_right_eq : splitChild? row27686Orientation.signs box27686_14_gram683_run0 0 0 3 7 (98866445962621) true = box27686_14_gram683_right := by decide +kernel

private def box27686_14_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram683_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_14_gram684_run0 : Option (Grid 12) := box27686_14_gram684_run0Rows.map Grid.ofRows
private theorem box27686_14_gram684_run0_eq : (box27686_14_gram683_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_14_gram684_run0 := by decide +kernel

private theorem box27686_14_gram684_run : box27686_14_gram683_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_14_gram684_run0 :=
  box27686_14_gram684_run0_eq

private def box27686_14_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram684_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram684_left : Option (Grid 12) := box27686_14_gram684_leftRows.map Grid.ofRows
private theorem box27686_14_gram684_left_eq : splitChild? row27686Orientation.signs box27686_14_gram684_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram684_left := by decide +kernel

private def box27686_14_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram684_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram684_right : Option (Grid 12) := box27686_14_gram684_rightRows.map Grid.ofRows
private theorem box27686_14_gram684_right_eq : splitChild? row27686Orientation.signs box27686_14_gram684_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram684_right := by decide +kernel

private def box27686_14_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram684_left.bind (run row27686Orientation.signs 9 0x87a1873080a4a08487a38493a471a3714371))).map Grid.toRows)
private def box27686_14_gram685_run0 : Option (Grid 12) := box27686_14_gram685_run0Rows.map Grid.ofRows
private theorem box27686_14_gram685_run0_eq : (box27686_14_gram684_left.bind (run row27686Orientation.signs 9 0x87a1873080a4a08487a38493a471a3714371)) = box27686_14_gram685_run0 := by decide +kernel

private theorem box27686_14_gram685_run : box27686_14_gram684_left.bind (run row27686Orientation.signs 9 0x87a1873080a4a08487a38493a471a3714371) = box27686_14_gram685_run0 :=
  box27686_14_gram685_run0_eq

def box27686_14_gram685 : Tree 12 := .close 9 0x87a1873080a4a08487a38493a471a3714371
private theorem box27686_14_gram685_checked : box27686_14_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram685_run (by decide +kernel)

private def box27686_14_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram684_right.bind (run row27686Orientation.signs 9 0x8174817387a187a3849381939143a3714371))).map Grid.toRows)
private def box27686_14_gram686_run0 : Option (Grid 12) := box27686_14_gram686_run0Rows.map Grid.ofRows
private theorem box27686_14_gram686_run0_eq : (box27686_14_gram684_right.bind (run row27686Orientation.signs 9 0x8174817387a187a3849381939143a3714371)) = box27686_14_gram686_run0 := by decide +kernel

private theorem box27686_14_gram686_run : box27686_14_gram684_right.bind (run row27686Orientation.signs 9 0x8174817387a187a3849381939143a3714371) = box27686_14_gram686_run0 :=
  box27686_14_gram686_run0_eq

def box27686_14_gram686 : Tree 12 := .close 9 0x8174817387a187a3849381939143a3714371
private theorem box27686_14_gram686_checked : box27686_14_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram686_run (by decide +kernel)

def box27686_14_gram684 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-79087867400196) box27686_14_gram685 box27686_14_gram686
private theorem box27686_14_gram684_checked : box27686_14_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram684_run box27686_14_gram684_left_eq box27686_14_gram684_right_eq box27686_14_gram685_checked box27686_14_gram686_checked

private def box27686_14_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram683_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031))).map Grid.toRows)
private def box27686_14_gram687_run0 : Option (Grid 12) := box27686_14_gram687_run0Rows.map Grid.ofRows
private theorem box27686_14_gram687_run0_eq : (box27686_14_gram683_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031)) = box27686_14_gram687_run0 := by decide +kernel

private theorem box27686_14_gram687_run : box27686_14_gram683_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031) = box27686_14_gram687_run0 :=
  box27686_14_gram687_run0_eq

def box27686_14_gram687 : Tree 12 := .close 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031
private theorem box27686_14_gram687_checked : box27686_14_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram683_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram687_run (by decide +kernel)

def box27686_14_gram683 : Tree 12 := .split 8 0x4351a051a94184a7507375a154a1a471 3 7 (98866445962621) box27686_14_gram684 box27686_14_gram687
private theorem box27686_14_gram683_checked : box27686_14_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram679_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram683_run box27686_14_gram683_left_eq box27686_14_gram683_right_eq box27686_14_gram684_checked box27686_14_gram687_checked

def box27686_14_gram679 : Tree 12 := .split 4 0x8073847187317031 1 10 (90676120585678) box27686_14_gram680 box27686_14_gram683
private theorem box27686_14_gram679_checked : box27686_14_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram677_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram679_run box27686_14_gram679_left_eq box27686_14_gram679_right_eq box27686_14_gram680_checked box27686_14_gram683_checked

def box27686_14_gram677 : Tree 12 := .split 8 0x3210a273213032102130321021733271 1 7 (-90676120585679) box27686_14_gram678 box27686_14_gram679
private theorem box27686_14_gram677_checked : box27686_14_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram659_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram677_run box27686_14_gram677_left_eq box27686_14_gram677_right_eq box27686_14_gram678_checked box27686_14_gram679_checked

def box27686_14_gram659 : Tree 12 := .split 0 0x0 3 7 (86900645242856) box27686_14_gram660 box27686_14_gram677
private theorem box27686_14_gram659_checked : box27686_14_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram659_run box27686_14_gram659_left_eq box27686_14_gram659_right_eq box27686_14_gram660_checked box27686_14_gram677_checked

def box27686_14_gram643 : Tree 12 := .split 0 0x0 1 10 (67499614214712) box27686_14_gram644 box27686_14_gram659
theorem box27686_14_gram643_checked : box27686_14_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram643_run box27686_14_gram643_left_eq box27686_14_gram643_right_eq box27686_14_gram644_checked box27686_14_gram659_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
