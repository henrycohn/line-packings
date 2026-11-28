module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram560_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram561_run0 : Option (Grid 12) := box27686_6_gram561_run0Rows.map Grid.ofRows
private theorem box27686_6_gram561_run0_eq : (box27686_6_gram560_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram561_run0 := by decide +kernel

private theorem box27686_6_gram561_run : box27686_6_gram560_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram561_run0 :=
  box27686_6_gram561_run0_eq

private def box27686_6_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram561_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram561_left : Option (Grid 12) := box27686_6_gram561_leftRows.map Grid.ofRows
private theorem box27686_6_gram561_left_eq : splitChild? row27686Orientation.signs box27686_6_gram561_run0 0 0 1 10 (87423006527693) false = box27686_6_gram561_left := by decide +kernel

private def box27686_6_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram561_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram561_right : Option (Grid 12) := box27686_6_gram561_rightRows.map Grid.ofRows
private theorem box27686_6_gram561_right_eq : splitChild? row27686Orientation.signs box27686_6_gram561_run0 0 0 1 10 (87423006527693) true = box27686_6_gram561_right := by decide +kernel

private def box27686_6_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram561_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807340818471874184a08490a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_6_gram562_run0 : Option (Grid 12) := box27686_6_gram562_run0Rows.map Grid.ofRows
private theorem box27686_6_gram562_run0_eq : (box27686_6_gram561_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807340818471874184a08490a0814081a0518490983084a781738073507387a175a1a471)) = box27686_6_gram562_run0 := by decide +kernel

private theorem box27686_6_gram562_run : box27686_6_gram561_left.bind (run row27686Orientation.signs 24 0xa87187418490984071848174807340818471874184a08490a0814081a0518490983084a781738073507387a175a1a471) = box27686_6_gram562_run0 :=
  box27686_6_gram562_run0_eq

def box27686_6_gram562 : Tree 12 := .close 24 0xa87187418490984071848174807340818471874184a08490a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_6_gram562_checked : box27686_6_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram561_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram562_run (by decide +kernel)

private def box27686_6_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram561_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471))).map Grid.toRows)
private def box27686_6_gram563_run0 : Option (Grid 12) := box27686_6_gram563_run0Rows.map Grid.ofRows
private theorem box27686_6_gram563_run0_eq : (box27686_6_gram561_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471)) = box27686_6_gram563_run0 := by decide +kernel

private theorem box27686_6_gram563_run : box27686_6_gram561_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471) = box27686_6_gram563_run0 :=
  box27686_6_gram563_run0_eq

private def box27686_6_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram563_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram563_left : Option (Grid 12) := box27686_6_gram563_leftRows.map Grid.ofRows
private theorem box27686_6_gram563_left_eq : splitChild? row27686Orientation.signs box27686_6_gram563_run0 0 0 3 7 (96392489010586) false = box27686_6_gram563_left := by decide +kernel

private def box27686_6_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram563_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram563_right : Option (Grid 12) := box27686_6_gram563_rightRows.map Grid.ofRows
private theorem box27686_6_gram563_right_eq : splitChild? row27686Orientation.signs box27686_6_gram563_run0 0 0 3 7 (96392489010586) true = box27686_6_gram563_right := by decide +kernel

private def box27686_6_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram563_left.bind (run row27686Orientation.signs 30 0x97317194917497839183817387a198719731873181939173984091749783403184a084909830807387a14371a051403143a787a3a0735073a3717031))).map Grid.toRows)
private def box27686_6_gram564_run0 : Option (Grid 12) := box27686_6_gram564_run0Rows.map Grid.ofRows
private theorem box27686_6_gram564_run0_eq : (box27686_6_gram563_left.bind (run row27686Orientation.signs 30 0x97317194917497839183817387a198719731873181939173984091749783403184a084909830807387a14371a051403143a787a3a0735073a3717031)) = box27686_6_gram564_run0 := by decide +kernel

private theorem box27686_6_gram564_run : box27686_6_gram563_left.bind (run row27686Orientation.signs 30 0x97317194917497839183817387a198719731873181939173984091749783403184a084909830807387a14371a051403143a787a3a0735073a3717031) = box27686_6_gram564_run0 :=
  box27686_6_gram564_run0_eq

def box27686_6_gram564 : Tree 12 := .close 30 0x97317194917497839183817387a198719731873181939173984091749783403184a084909830807387a14371a051403143a787a3a0735073a3717031
private theorem box27686_6_gram564_checked : box27686_6_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram564_run (by decide +kernel)

private def box27686_6_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram563_right.bind (run row27686Orientation.signs 25 0x8174817387a181939173849091749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031))).map Grid.toRows)
private def box27686_6_gram565_run0 : Option (Grid 12) := box27686_6_gram565_run0Rows.map Grid.ofRows
private theorem box27686_6_gram565_run0_eq : (box27686_6_gram563_right.bind (run row27686Orientation.signs 25 0x8174817387a181939173849091749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031)) = box27686_6_gram565_run0 := by decide +kernel

private theorem box27686_6_gram565_run : box27686_6_gram563_right.bind (run row27686Orientation.signs 25 0x8174817387a181939173849091749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031) = box27686_6_gram565_run0 :=
  box27686_6_gram565_run0_eq

def box27686_6_gram565 : Tree 12 := .close 25 0x8174817387a181939173849091749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031
private theorem box27686_6_gram565_checked : box27686_6_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram563_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram565_run (by decide +kernel)

def box27686_6_gram563 : Tree 12 := .split 4 0x4351547175a1a471 3 7 (96392489010586) box27686_6_gram564 box27686_6_gram565
private theorem box27686_6_gram563_checked : box27686_6_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram563_run box27686_6_gram563_left_eq box27686_6_gram563_right_eq box27686_6_gram564_checked box27686_6_gram565_checked

def box27686_6_gram561 : Tree 12 := .split 2 0x84717031 1 10 (87423006527693) box27686_6_gram562 box27686_6_gram563
theorem box27686_6_gram561_checked : box27686_6_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram561_run box27686_6_gram561_left_eq box27686_6_gram561_right_eq box27686_6_gram562_checked box27686_6_gram563_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
