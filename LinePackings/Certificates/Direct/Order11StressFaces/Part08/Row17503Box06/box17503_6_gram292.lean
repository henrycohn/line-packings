module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram291_left.bind (run row17503Orientation.signs 4 0xa38787a1a87187a1))).map Grid.toRows)
private def box17503_6_gram292_run0 : Option (Grid 11) := box17503_6_gram292_run0Rows.map Grid.ofRows
private theorem box17503_6_gram292_run0_eq : (box17503_6_gram291_left.bind (run row17503Orientation.signs 4 0xa38787a1a87187a1)) = box17503_6_gram292_run0 := by decide +kernel

private theorem box17503_6_gram292_run : box17503_6_gram291_left.bind (run row17503Orientation.signs 4 0xa38787a1a87187a1) = box17503_6_gram292_run0 :=
  box17503_6_gram292_run0_eq

private def box17503_6_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram292_run0 0 0 1 10 (44590193718657) false).map Grid.toRows)
private def box17503_6_gram292_left : Option (Grid 11) := box17503_6_gram292_leftRows.map Grid.ofRows
private theorem box17503_6_gram292_left_eq : splitChild? row17503Orientation.signs box17503_6_gram292_run0 0 0 1 10 (44590193718657) false = box17503_6_gram292_left := by decide +kernel

private def box17503_6_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram292_run0 0 0 1 10 (44590193718657) true).map Grid.toRows)
private def box17503_6_gram292_right : Option (Grid 11) := box17503_6_gram292_rightRows.map Grid.ofRows
private theorem box17503_6_gram292_right_eq : splitChild? row17503Orientation.signs box17503_6_gram292_run0 0 0 1 10 (44590193718657) true = box17503_6_gram292_right := by decide +kernel

private def box17503_6_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram292_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371))).map Grid.toRows)
private def box17503_6_gram293_run0 : Option (Grid 11) := box17503_6_gram293_run0Rows.map Grid.ofRows
private theorem box17503_6_gram293_run0_eq : (box17503_6_gram292_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371)) = box17503_6_gram293_run0 := by decide +kernel

private theorem box17503_6_gram293_run : box17503_6_gram292_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371) = box17503_6_gram293_run0 :=
  box17503_6_gram293_run0_eq

def box17503_6_gram293 : Tree 11 := .close 4 0xa87387a1a871a371
private theorem box17503_6_gram293_checked : box17503_6_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram292_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram293_run (by decide +kernel)

private def box17503_6_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram292_right.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a387a1a871))).map Grid.toRows)
private def box17503_6_gram294_run0 : Option (Grid 11) := box17503_6_gram294_run0Rows.map Grid.ofRows
private theorem box17503_6_gram294_run0_eq : (box17503_6_gram292_right.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a387a1a871)) = box17503_6_gram294_run0 := by decide +kernel

private def box17503_6_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram294_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3))).map Grid.toRows)
private def box17503_6_gram294_run8 : Option (Grid 11) := box17503_6_gram294_run8Rows.map Grid.ofRows
private theorem box17503_6_gram294_run8_eq : (box17503_6_gram294_run0.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3)) = box17503_6_gram294_run8 := by decide +kernel

private def box17503_6_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram294_run8.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871))).map Grid.toRows)
private def box17503_6_gram294_run16 : Option (Grid 11) := box17503_6_gram294_run16Rows.map Grid.ofRows
private theorem box17503_6_gram294_run16_eq : (box17503_6_gram294_run8.bind (run row17503Orientation.signs 8 0x20a1a281a081a87181a787a380737081a871a38787a3a871)) = box17503_6_gram294_run16 := by decide +kernel

private def box17503_6_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram294_run16.bind (run row17503Orientation.signs 4 0x20a1a281a081a871))).map Grid.toRows)
private def box17503_6_gram294_run24 : Option (Grid 11) := box17503_6_gram294_run24Rows.map Grid.ofRows
private theorem box17503_6_gram294_run24_eq : (box17503_6_gram294_run16.bind (run row17503Orientation.signs 4 0x20a1a281a081a871)) = box17503_6_gram294_run24 := by decide +kernel

private theorem box17503_6_gram294_run : box17503_6_gram292_right.bind (run row17503Orientation.signs 28 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a387a1a871) = box17503_6_gram294_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a387a1a871 box17503_6_gram294_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3 box17503_6_gram294_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x20a1a281a081a87181a787a380737081a871a38787a3a871 box17503_6_gram294_run16_eq (box17503_6_gram294_run24_eq)))

def box17503_6_gram294 : Tree 11 := .close 28 0x20a1a281a081a87181a787a380737081a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a3a871a38787a387a1a871
private theorem box17503_6_gram294_checked : box17503_6_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram292_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram294_run (by decide +kernel)

def box17503_6_gram292 : Tree 11 := .split 4 0xa38787a1a87187a1 1 10 (44590193718657) box17503_6_gram293 box17503_6_gram294
theorem box17503_6_gram292_checked : box17503_6_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram291_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram292_run box17503_6_gram292_left_eq box17503_6_gram292_right_eq box17503_6_gram293_checked box17503_6_gram294_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
