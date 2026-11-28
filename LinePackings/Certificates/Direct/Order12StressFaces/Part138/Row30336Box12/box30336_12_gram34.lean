module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box12.Bounds

/-! # Gram checks for row 30336 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram6_right.bind (run row30336Orientation.signs 1 0xa687))).map Grid.toRows)
private def box30336_12_gram34_run0 : Option (Grid 12) := box30336_12_gram34_run0Rows.map Grid.ofRows
private theorem box30336_12_gram34_run0_eq : (box30336_12_gram6_right.bind (run row30336Orientation.signs 1 0xa687)) = box30336_12_gram34_run0 := by decide +kernel

private theorem box30336_12_gram34_run : box30336_12_gram6_right.bind (run row30336Orientation.signs 1 0xa687) = box30336_12_gram34_run0 :=
  box30336_12_gram34_run0_eq

private def box30336_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram34_run0 0 0 4 7 (-70861200318567) false).map Grid.toRows)
private def box30336_12_gram34_left : Option (Grid 12) := box30336_12_gram34_leftRows.map Grid.ofRows
private theorem box30336_12_gram34_left_eq : splitChild? row30336Orientation.signs box30336_12_gram34_run0 0 0 4 7 (-70861200318567) false = box30336_12_gram34_left := by decide +kernel

private def box30336_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram34_run0 0 0 4 7 (-70861200318567) true).map Grid.toRows)
private def box30336_12_gram34_right : Option (Grid 12) := box30336_12_gram34_rightRows.map Grid.ofRows
private theorem box30336_12_gram34_right_eq : splitChild? row30336Orientation.signs box30336_12_gram34_run0 0 0 4 7 (-70861200318567) true = box30336_12_gram34_right := by decide +kernel

private def box30336_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram34_left.bind (run row30336Orientation.signs 14 0x76a863a872a8a87672a676a8a197b38787a682a6a694648771b4a974))).map Grid.toRows)
private def box30336_12_gram35_run0 : Option (Grid 12) := box30336_12_gram35_run0Rows.map Grid.ofRows
private theorem box30336_12_gram35_run0_eq : (box30336_12_gram34_left.bind (run row30336Orientation.signs 14 0x76a863a872a8a87672a676a8a197b38787a682a6a694648771b4a974)) = box30336_12_gram35_run0 := by decide +kernel

private theorem box30336_12_gram35_run : box30336_12_gram34_left.bind (run row30336Orientation.signs 14 0x76a863a872a8a87672a676a8a197b38787a682a6a694648771b4a974) = box30336_12_gram35_run0 :=
  box30336_12_gram35_run0_eq

private def box30336_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram35_run0 0 0 4 7 (-92997719735622) false).map Grid.toRows)
private def box30336_12_gram35_left : Option (Grid 12) := box30336_12_gram35_leftRows.map Grid.ofRows
private theorem box30336_12_gram35_left_eq : splitChild? row30336Orientation.signs box30336_12_gram35_run0 0 0 4 7 (-92997719735622) false = box30336_12_gram35_left := by decide +kernel

private def box30336_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_12_gram35_run0 0 0 4 7 (-92997719735622) true).map Grid.toRows)
private def box30336_12_gram35_right : Option (Grid 12) := box30336_12_gram35_rightRows.map Grid.ofRows
private theorem box30336_12_gram35_right_eq : splitChild? row30336Orientation.signs box30336_12_gram35_run0 0 0 4 7 (-92997719735622) true = box30336_12_gram35_right := by decide +kernel

private def box30336_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram35_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_12_gram36_run0 : Option (Grid 12) := box30336_12_gram36_run0Rows.map Grid.ofRows
private theorem box30336_12_gram36_run0_eq : (box30336_12_gram35_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_12_gram36_run0 := by decide +kernel

private theorem box30336_12_gram36_run : box30336_12_gram35_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_12_gram36_run0 :=
  box30336_12_gram36_run0_eq

def box30336_12_gram36 : Tree 12 := .close 1 0x8074
private theorem box30336_12_gram36_checked : box30336_12_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box30336_12_gram36_run (by decide +kernel)

private def box30336_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram35_right.bind (run row30336Orientation.signs 23 0x432121303120321043b731b7b387328742864376217672838273726387322130321063a831b7a376217671a46174))).map Grid.toRows)
private def box30336_12_gram37_run0 : Option (Grid 12) := box30336_12_gram37_run0Rows.map Grid.ofRows
private theorem box30336_12_gram37_run0_eq : (box30336_12_gram35_right.bind (run row30336Orientation.signs 23 0x432121303120321043b731b7b387328742864376217672838273726387322130321063a831b7a376217671a46174)) = box30336_12_gram37_run0 := by decide +kernel

private theorem box30336_12_gram37_run : box30336_12_gram35_right.bind (run row30336Orientation.signs 23 0x432121303120321043b731b7b387328742864376217672838273726387322130321063a831b7a376217671a46174) = box30336_12_gram37_run0 :=
  box30336_12_gram37_run0_eq

def box30336_12_gram37 : Tree 12 := .close 23 0x432121303120321043b731b7b387328742864376217672838273726387322130321063a831b7a376217671a46174
private theorem box30336_12_gram37_checked : box30336_12_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram37_run (by decide +kernel)

def box30336_12_gram35 : Tree 12 := .split 14 0x76a863a872a8a87672a676a8a197b38787a682a6a694648771b4a974 4 7 (-92997719735622) box30336_12_gram36 box30336_12_gram37
private theorem box30336_12_gram35_checked : box30336_12_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box30336_12_gram35_run box30336_12_gram35_left_eq box30336_12_gram35_right_eq box30336_12_gram36_checked box30336_12_gram37_checked

private def box30336_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_12_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974))).map Grid.toRows)
private def box30336_12_gram38_run0 : Option (Grid 12) := box30336_12_gram38_run0Rows.map Grid.ofRows
private theorem box30336_12_gram38_run0_eq : (box30336_12_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974)) = box30336_12_gram38_run0 := by decide +kernel

private theorem box30336_12_gram38_run : box30336_12_gram34_right.bind (run row30336Orientation.signs 5 0xa97474a9a97474a9a974) = box30336_12_gram38_run0 :=
  box30336_12_gram38_run0_eq

def box30336_12_gram38 : Tree 12 := .close 5 0xa97474a9a97474a9a974
private theorem box30336_12_gram38_checked : box30336_12_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_12_gram38_run (by decide +kernel)

def box30336_12_gram34 : Tree 12 := .split 1 0xa687 4 7 (-70861200318567) box30336_12_gram35 box30336_12_gram38
theorem box30336_12_gram34_checked : box30336_12_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_12_gram34_run box30336_12_gram34_left_eq box30336_12_gram34_right_eq box30336_12_gram35_checked box30336_12_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
