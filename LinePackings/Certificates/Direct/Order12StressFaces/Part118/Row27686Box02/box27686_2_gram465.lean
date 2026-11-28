module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram464_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram465_run0 : Option (Grid 12) := box27686_2_gram465_run0Rows.map Grid.ofRows
private theorem box27686_2_gram465_run0_eq : (box27686_2_gram464_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram465_run0 := by decide +kernel

private theorem box27686_2_gram465_run : box27686_2_gram464_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram465_run0 :=
  box27686_2_gram465_run0_eq

private def box27686_2_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram465_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram465_left : Option (Grid 12) := box27686_2_gram465_leftRows.map Grid.ofRows
private theorem box27686_2_gram465_left_eq : splitChild? row27686Orientation.signs box27686_2_gram465_run0 0 0 1 10 (85803722768117) false = box27686_2_gram465_left := by decide +kernel

private def box27686_2_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram465_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram465_right : Option (Grid 12) := box27686_2_gram465_rightRows.map Grid.ofRows
private theorem box27686_2_gram465_right_eq : splitChild? row27686Orientation.signs box27686_2_gram465_run0 0 0 1 10 (85803722768117) true = box27686_2_gram465_right := by decide +kernel

private def box27686_2_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram465_left.bind (run row27686Orientation.signs 12 0xa87187317184817484a1a4818490983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram466_run0 : Option (Grid 12) := box27686_2_gram466_run0Rows.map Grid.ofRows
private theorem box27686_2_gram466_run0_eq : (box27686_2_gram465_left.bind (run row27686Orientation.signs 12 0xa87187317184817484a1a4818490983084a7807387a1a471)) = box27686_2_gram466_run0 := by decide +kernel

private theorem box27686_2_gram466_run : box27686_2_gram465_left.bind (run row27686Orientation.signs 12 0xa87187317184817484a1a4818490983084a7807387a1a471) = box27686_2_gram466_run0 :=
  box27686_2_gram466_run0_eq

def box27686_2_gram466 : Tree 12 := .close 12 0xa87187317184817484a1a4818490983084a7807387a1a471
private theorem box27686_2_gram466_checked : box27686_2_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram465_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram466_run (by decide +kernel)

private def box27686_2_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram465_right.bind (run row27686Orientation.signs 15 0x917497839180984084a0a081a0518490983084a78073507387a175a1a471))).map Grid.toRows)
private def box27686_2_gram467_run0 : Option (Grid 12) := box27686_2_gram467_run0Rows.map Grid.ofRows
private theorem box27686_2_gram467_run0_eq : (box27686_2_gram465_right.bind (run row27686Orientation.signs 15 0x917497839180984084a0a081a0518490983084a78073507387a175a1a471)) = box27686_2_gram467_run0 := by decide +kernel

private theorem box27686_2_gram467_run : box27686_2_gram465_right.bind (run row27686Orientation.signs 15 0x917497839180984084a0a081a0518490983084a78073507387a175a1a471) = box27686_2_gram467_run0 :=
  box27686_2_gram467_run0_eq

private def box27686_2_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram467_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram467_left : Option (Grid 12) := box27686_2_gram467_leftRows.map Grid.ofRows
private theorem box27686_2_gram467_left_eq : splitChild? row27686Orientation.signs box27686_2_gram467_run0 0 0 3 7 (95169813882844) false = box27686_2_gram467_left := by decide +kernel

private def box27686_2_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram467_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram467_right : Option (Grid 12) := box27686_2_gram467_rightRows.map Grid.ofRows
private theorem box27686_2_gram467_right_eq : splitChild? row27686Orientation.signs box27686_2_gram467_run0 0 0 3 7 (95169813882844) true = box27686_2_gram467_right := by decide +kernel

private def box27686_2_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram467_left.bind (run row27686Orientation.signs 16 0x9174978391839173817387a19871873191748193978391739871973191749783))).map Grid.toRows)
private def box27686_2_gram468_run0 : Option (Grid 12) := box27686_2_gram468_run0Rows.map Grid.ofRows
private theorem box27686_2_gram468_run0_eq : (box27686_2_gram467_left.bind (run row27686Orientation.signs 16 0x9174978391839173817387a19871873191748193978391739871973191749783)) = box27686_2_gram468_run0 := by decide +kernel

private theorem box27686_2_gram468_run : box27686_2_gram467_left.bind (run row27686Orientation.signs 16 0x9174978391839173817387a19871873191748193978391739871973191749783) = box27686_2_gram468_run0 :=
  box27686_2_gram468_run0_eq

def box27686_2_gram468 : Tree 12 := .close 16 0x9174978391839173817387a19871873191748193978391739871973191749783
private theorem box27686_2_gram468_checked : box27686_2_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram468_run (by decide +kernel)

private def box27686_2_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram467_right.bind (run row27686Orientation.signs 21 0x87a187919731719491748193978391839173817387a19871973187319174819397839173987197318731))).map Grid.toRows)
private def box27686_2_gram469_run0 : Option (Grid 12) := box27686_2_gram469_run0Rows.map Grid.ofRows
private theorem box27686_2_gram469_run0_eq : (box27686_2_gram467_right.bind (run row27686Orientation.signs 21 0x87a187919731719491748193978391839173817387a19871973187319174819397839173987197318731)) = box27686_2_gram469_run0 := by decide +kernel

private theorem box27686_2_gram469_run : box27686_2_gram467_right.bind (run row27686Orientation.signs 21 0x87a187919731719491748193978391839173817387a19871973187319174819397839173987197318731) = box27686_2_gram469_run0 :=
  box27686_2_gram469_run0_eq

def box27686_2_gram469 : Tree 12 := .close 21 0x87a187919731719491748193978391839173817387a19871973187319174819397839173987197318731
private theorem box27686_2_gram469_checked : box27686_2_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram467_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram469_run (by decide +kernel)

def box27686_2_gram467 : Tree 12 := .split 15 0x917497839180984084a0a081a0518490983084a78073507387a175a1a471 3 7 (95169813882844) box27686_2_gram468 box27686_2_gram469
private theorem box27686_2_gram467_checked : box27686_2_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram465_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram467_run box27686_2_gram467_left_eq box27686_2_gram467_right_eq box27686_2_gram468_checked box27686_2_gram469_checked

def box27686_2_gram465 : Tree 12 := .split 2 0x84717031 1 10 (85803722768117) box27686_2_gram466 box27686_2_gram467
theorem box27686_2_gram465_checked : box27686_2_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram464_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram465_run box27686_2_gram465_left_eq box27686_2_gram465_right_eq box27686_2_gram466_checked box27686_2_gram467_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
