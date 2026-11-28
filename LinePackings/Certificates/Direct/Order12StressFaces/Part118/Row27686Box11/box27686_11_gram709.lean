module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram708_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram709_run0 : Option (Grid 12) := box27686_11_gram709_run0Rows.map Grid.ofRows
private theorem box27686_11_gram709_run0_eq : (box27686_11_gram708_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram709_run0 := by decide +kernel

private theorem box27686_11_gram709_run : box27686_11_gram708_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram709_run0 :=
  box27686_11_gram709_run0_eq

private def box27686_11_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram709_run0 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram709_left : Option (Grid 12) := box27686_11_gram709_leftRows.map Grid.ofRows
private theorem box27686_11_gram709_left_eq : splitChild? row27686Orientation.signs box27686_11_gram709_run0 0 0 1 10 (89453929917238) false = box27686_11_gram709_left := by decide +kernel

private def box27686_11_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram709_run0 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram709_right : Option (Grid 12) := box27686_11_gram709_rightRows.map Grid.ofRows
private theorem box27686_11_gram709_right_eq : splitChild? row27686Orientation.signs box27686_11_gram709_run0 0 0 1 10 (89453929917238) true = box27686_11_gram709_right := by decide +kernel

private def box27686_11_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram709_left.bind (run row27686Orientation.signs 29 0x873171848174817387a18471874184909840819391738173408184a09174978387a1a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_11_gram710_run0 : Option (Grid 12) := box27686_11_gram710_run0Rows.map Grid.ofRows
private theorem box27686_11_gram710_run0_eq : (box27686_11_gram709_left.bind (run row27686Orientation.signs 29 0x873171848174817387a18471874184909840819391738173408184a09174978387a1a0814081a0518490983084a781738073507387a175a1a471)) = box27686_11_gram710_run0 := by decide +kernel

private theorem box27686_11_gram710_run : box27686_11_gram709_left.bind (run row27686Orientation.signs 29 0x873171848174817387a18471874184909840819391738173408184a09174978387a1a0814081a0518490983084a781738073507387a175a1a471) = box27686_11_gram710_run0 :=
  box27686_11_gram710_run0_eq

def box27686_11_gram710 : Tree 12 := .close 29 0x873171848174817387a18471874184909840819391738173408184a09174978387a1a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_11_gram710_checked : box27686_11_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram710_run (by decide +kernel)

private def box27686_11_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram709_right.bind (run row27686Orientation.signs 3 0x4351547175a1))).map Grid.toRows)
private def box27686_11_gram711_run0 : Option (Grid 12) := box27686_11_gram711_run0Rows.map Grid.ofRows
private theorem box27686_11_gram711_run0_eq : (box27686_11_gram709_right.bind (run row27686Orientation.signs 3 0x4351547175a1)) = box27686_11_gram711_run0 := by decide +kernel

private theorem box27686_11_gram711_run : box27686_11_gram709_right.bind (run row27686Orientation.signs 3 0x4351547175a1) = box27686_11_gram711_run0 :=
  box27686_11_gram711_run0_eq

private def box27686_11_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram711_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram711_left : Option (Grid 12) := box27686_11_gram711_leftRows.map Grid.ofRows
private theorem box27686_11_gram711_left_eq : splitChild? row27686Orientation.signs box27686_11_gram711_run0 0 0 3 7 (97934230229851) false = box27686_11_gram711_left := by decide +kernel

private def box27686_11_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram711_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram711_right : Option (Grid 12) := box27686_11_gram711_rightRows.map Grid.ofRows
private theorem box27686_11_gram711_right_eq : splitChild? row27686Orientation.signs box27686_11_gram711_run0 0 0 3 7 (97934230229851) true = box27686_11_gram711_right := by decide +kernel

private def box27686_11_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram711_left.bind (run row27686Orientation.signs 19 0x87a187318193917398719174978387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_11_gram712_run0 : Option (Grid 12) := box27686_11_gram712_run0Rows.map Grid.ofRows
private theorem box27686_11_gram712_run0_eq : (box27686_11_gram711_left.bind (run row27686Orientation.signs 19 0x87a187318193917398719174978387a1873181939173917497839830807387a187a3a3717031)) = box27686_11_gram712_run0 := by decide +kernel

private theorem box27686_11_gram712_run : box27686_11_gram711_left.bind (run row27686Orientation.signs 19 0x87a187318193917398719174978387a1873181939173917497839830807387a187a3a3717031) = box27686_11_gram712_run0 :=
  box27686_11_gram712_run0_eq

def box27686_11_gram712 : Tree 12 := .close 19 0x87a187318193917398719174978387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_11_gram712_checked : box27686_11_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram712_run (by decide +kernel)

private def box27686_11_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram711_right.bind (run row27686Orientation.signs 12 0x8493a9414031983087a3807350739143a371437187317031))).map Grid.toRows)
private def box27686_11_gram713_run0 : Option (Grid 12) := box27686_11_gram713_run0Rows.map Grid.ofRows
private theorem box27686_11_gram713_run0_eq : (box27686_11_gram711_right.bind (run row27686Orientation.signs 12 0x8493a9414031983087a3807350739143a371437187317031)) = box27686_11_gram713_run0 := by decide +kernel

private theorem box27686_11_gram713_run : box27686_11_gram711_right.bind (run row27686Orientation.signs 12 0x8493a9414031983087a3807350739143a371437187317031) = box27686_11_gram713_run0 :=
  box27686_11_gram713_run0_eq

private def box27686_11_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram713_run0 0 0 1 10 (101108986783525) false).map Grid.toRows)
private def box27686_11_gram713_left : Option (Grid 12) := box27686_11_gram713_leftRows.map Grid.ofRows
private theorem box27686_11_gram713_left_eq : splitChild? row27686Orientation.signs box27686_11_gram713_run0 0 0 1 10 (101108986783525) false = box27686_11_gram713_left := by decide +kernel

private def box27686_11_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram713_run0 0 0 1 10 (101108986783525) true).map Grid.toRows)
private def box27686_11_gram713_right : Option (Grid 12) := box27686_11_gram713_rightRows.map Grid.ofRows
private theorem box27686_11_gram713_right_eq : splitChild? row27686Orientation.signs box27686_11_gram713_run0 0 0 1 10 (101108986783525) true = box27686_11_gram713_right := by decide +kernel

private def box27686_11_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram713_left.bind (run row27686Orientation.signs 30 0x8174817387a184909840719491748174978391838173807387a140818471874198a084a08490a9809180a940984084a78173a073807387a1a471a051))).map Grid.toRows)
private def box27686_11_gram714_run0 : Option (Grid 12) := box27686_11_gram714_run0Rows.map Grid.ofRows
private theorem box27686_11_gram714_run0_eq : (box27686_11_gram713_left.bind (run row27686Orientation.signs 30 0x8174817387a184909840719491748174978391838173807387a140818471874198a084a08490a9809180a940984084a78173a073807387a1a471a051)) = box27686_11_gram714_run0 := by decide +kernel

private theorem box27686_11_gram714_run : box27686_11_gram713_left.bind (run row27686Orientation.signs 30 0x8174817387a184909840719491748174978391838173807387a140818471874198a084a08490a9809180a940984084a78173a073807387a1a471a051) = box27686_11_gram714_run0 :=
  box27686_11_gram714_run0_eq

def box27686_11_gram714 : Tree 12 := .close 30 0x8174817387a184909840719491748174978391838173807387a140818471874198a084a08490a9809180a940984084a78173a073807387a1a471a051
private theorem box27686_11_gram714_checked : box27686_11_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram713_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram714_run (by decide +kernel)

private def box27686_11_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram713_right.bind (run row27686Orientation.signs 22 0x8194819384717194917497839183817387a187318193917391749783874184a084909830807387a1a471a051))).map Grid.toRows)
private def box27686_11_gram715_run0 : Option (Grid 12) := box27686_11_gram715_run0Rows.map Grid.ofRows
private theorem box27686_11_gram715_run0_eq : (box27686_11_gram713_right.bind (run row27686Orientation.signs 22 0x8194819384717194917497839183817387a187318193917391749783874184a084909830807387a1a471a051)) = box27686_11_gram715_run0 := by decide +kernel

private theorem box27686_11_gram715_run : box27686_11_gram713_right.bind (run row27686Orientation.signs 22 0x8194819384717194917497839183817387a187318193917391749783874184a084909830807387a1a471a051) = box27686_11_gram715_run0 :=
  box27686_11_gram715_run0_eq

def box27686_11_gram715 : Tree 12 := .close 22 0x8194819384717194917497839183817387a187318193917391749783874184a084909830807387a1a471a051
private theorem box27686_11_gram715_checked : box27686_11_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram715_run (by decide +kernel)

def box27686_11_gram713 : Tree 12 := .split 12 0x8493a9414031983087a3807350739143a371437187317031 1 10 (101108986783525) box27686_11_gram714 box27686_11_gram715
private theorem box27686_11_gram713_checked : box27686_11_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram711_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram713_run box27686_11_gram713_left_eq box27686_11_gram713_right_eq box27686_11_gram714_checked box27686_11_gram715_checked

def box27686_11_gram711 : Tree 12 := .split 3 0x4351547175a1 3 7 (97934230229851) box27686_11_gram712 box27686_11_gram713
private theorem box27686_11_gram711_checked : box27686_11_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram711_run box27686_11_gram711_left_eq box27686_11_gram711_right_eq box27686_11_gram712_checked box27686_11_gram713_checked

def box27686_11_gram709 : Tree 12 := .split 2 0x84717031 1 10 (89453929917238) box27686_11_gram710 box27686_11_gram711
theorem box27686_11_gram709_checked : box27686_11_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram709_run box27686_11_gram709_left_eq box27686_11_gram709_right_eq box27686_11_gram710_checked box27686_11_gram711_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
