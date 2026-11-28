module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram608_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_8_gram609_run0 : Option (Grid 12) := box27686_8_gram609_run0Rows.map Grid.ofRows
private theorem box27686_8_gram609_run0_eq : (box27686_8_gram608_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_8_gram609_run0 := by decide +kernel

private theorem box27686_8_gram609_run : box27686_8_gram608_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_8_gram609_run0 :=
  box27686_8_gram609_run0_eq

private def box27686_8_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram609_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram609_left : Option (Grid 12) := box27686_8_gram609_leftRows.map Grid.ofRows
private theorem box27686_8_gram609_left_eq : splitChild? row27686Orientation.signs box27686_8_gram609_run0 0 0 1 10 (88234466724835) false = box27686_8_gram609_left := by decide +kernel

private def box27686_8_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram609_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram609_right : Option (Grid 12) := box27686_8_gram609_rightRows.map Grid.ofRows
private theorem box27686_8_gram609_right_eq : splitChild? row27686Orientation.signs box27686_8_gram609_run0 0 0 1 10 (88234466724835) true = box27686_8_gram609_right := by decide +kernel

private def box27686_8_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram609_left.bind (run row27686Orientation.signs 20 0x8174817387a184909840817487a184a1a481408184a08490a08198308173a073807387a1a471a371))).map Grid.toRows)
private def box27686_8_gram610_run0 : Option (Grid 12) := box27686_8_gram610_run0Rows.map Grid.ofRows
private theorem box27686_8_gram610_run0_eq : (box27686_8_gram609_left.bind (run row27686Orientation.signs 20 0x8174817387a184909840817487a184a1a481408184a08490a08198308173a073807387a1a471a371)) = box27686_8_gram610_run0 := by decide +kernel

private theorem box27686_8_gram610_run : box27686_8_gram609_left.bind (run row27686Orientation.signs 20 0x8174817387a184909840817487a184a1a481408184a08490a08198308173a073807387a1a471a371) = box27686_8_gram610_run0 :=
  box27686_8_gram610_run0_eq

def box27686_8_gram610 : Tree 12 := .close 20 0x8174817387a184909840817487a184a1a481408184a08490a08198308173a073807387a1a471a371
private theorem box27686_8_gram610_checked : box27686_8_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram609_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram610_run (by decide +kernel)

private def box27686_8_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram609_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471))).map Grid.toRows)
private def box27686_8_gram611_run0 : Option (Grid 12) := box27686_8_gram611_run0Rows.map Grid.ofRows
private theorem box27686_8_gram611_run0_eq : (box27686_8_gram609_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471)) = box27686_8_gram611_run0 := by decide +kernel

private theorem box27686_8_gram611_run : box27686_8_gram609_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471) = box27686_8_gram611_run0 :=
  box27686_8_gram611_run0_eq

private def box27686_8_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram611_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram611_left : Option (Grid 12) := box27686_8_gram611_leftRows.map Grid.ofRows
private theorem box27686_8_gram611_left_eq : splitChild? row27686Orientation.signs box27686_8_gram611_run0 0 0 3 7 (97007395969161) false = box27686_8_gram611_left := by decide +kernel

private def box27686_8_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram611_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram611_right : Option (Grid 12) := box27686_8_gram611_rightRows.map Grid.ofRows
private theorem box27686_8_gram611_right_eq : splitChild? row27686Orientation.signs box27686_8_gram611_run0 0 0 3 7 (97007395969161) true = box27686_8_gram611_right := by decide +kernel

private def box27686_8_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram611_left.bind (run row27686Orientation.signs 32 0x9174917397819871973191807194917497838173807387a18731903181939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031))).map Grid.toRows)
private def box27686_8_gram612_run0 : Option (Grid 12) := box27686_8_gram612_run0Rows.map Grid.ofRows
private theorem box27686_8_gram612_run0_eq : (box27686_8_gram611_left.bind (run row27686Orientation.signs 32 0x9174917397819871973191807194917497838173807387a18731903181939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031)) = box27686_8_gram612_run0 := by decide +kernel

private def box27686_8_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram612_run0.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_8_gram612_run32 : Option (Grid 12) := box27686_8_gram612_run32Rows.map Grid.ofRows
private theorem box27686_8_gram612_run32_eq : (box27686_8_gram612_run0.bind (run row27686Orientation.signs 1 0x9174)) = box27686_8_gram612_run32 := by decide +kernel

private theorem box27686_8_gram612_run : box27686_8_gram611_left.bind (run row27686Orientation.signs 33 0x9174917397819871973191807194917497838173807387a18731903181939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031) = box27686_8_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9174917397819871973191807194917497838173807387a18731903181939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031 box27686_8_gram612_run0_eq (box27686_8_gram612_run32_eq)

def box27686_8_gram612 : Tree 12 := .close 33 0x9174917397819871973191807194917497838173807387a18731903181939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031
private theorem box27686_8_gram612_checked : box27686_8_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram611_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram612_run (by decide +kernel)

private def box27686_8_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram611_right.bind (run row27686Orientation.signs 24 0x917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031))).map Grid.toRows)
private def box27686_8_gram613_run0 : Option (Grid 12) := box27686_8_gram613_run0Rows.map Grid.ofRows
private theorem box27686_8_gram613_run0_eq : (box27686_8_gram611_right.bind (run row27686Orientation.signs 24 0x917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031)) = box27686_8_gram613_run0 := by decide +kernel

private theorem box27686_8_gram613_run : box27686_8_gram611_right.bind (run row27686Orientation.signs 24 0x917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031) = box27686_8_gram613_run0 :=
  box27686_8_gram613_run0_eq

def box27686_8_gram613 : Tree 12 := .close 24 0x917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031
private theorem box27686_8_gram613_checked : box27686_8_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram611_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram613_run (by decide +kernel)

def box27686_8_gram611 : Tree 12 := .split 4 0x4351547175a1a471 3 7 (97007395969161) box27686_8_gram612 box27686_8_gram613
private theorem box27686_8_gram611_checked : box27686_8_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram611_run box27686_8_gram611_left_eq box27686_8_gram611_right_eq box27686_8_gram612_checked box27686_8_gram613_checked

def box27686_8_gram609 : Tree 12 := .split 2 0x84717031 1 10 (88234466724835) box27686_8_gram610 box27686_8_gram611
theorem box27686_8_gram609_checked : box27686_8_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram609_run box27686_8_gram609_left_eq box27686_8_gram609_right_eq box27686_8_gram610_checked box27686_8_gram611_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
