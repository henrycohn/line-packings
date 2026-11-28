module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1248_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_25_gram1249_run0 : Option (Grid 12) := box27686_25_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1249_run0_eq : (box27686_25_gram1248_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_25_gram1249_run0 := by decide +kernel

private theorem box27686_25_gram1249_run : box27686_25_gram1248_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_25_gram1249_run0 :=
  box27686_25_gram1249_run0_eq

private def box27686_25_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1249_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram1249_left : Option (Grid 12) := box27686_25_gram1249_leftRows.map Grid.ofRows
private theorem box27686_25_gram1249_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1249_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1249_left := by decide +kernel

private def box27686_25_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1249_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram1249_right : Option (Grid 12) := box27686_25_gram1249_rightRows.map Grid.ofRows
private theorem box27686_25_gram1249_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1249_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1249_right := by decide +kernel

private def box27686_25_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1249_left.bind (run row27686Orientation.signs 15 0x87a187418490984071848174408184718490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_25_gram1250_run0 : Option (Grid 12) := box27686_25_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1250_run0_eq : (box27686_25_gram1249_left.bind (run row27686Orientation.signs 15 0x87a187418490984071848174408184718490984084a78173807387a1a471)) = box27686_25_gram1250_run0 := by decide +kernel

private theorem box27686_25_gram1250_run : box27686_25_gram1249_left.bind (run row27686Orientation.signs 15 0x87a187418490984071848174408184718490984084a78173807387a1a471) = box27686_25_gram1250_run0 :=
  box27686_25_gram1250_run0_eq

def box27686_25_gram1250 : Tree 12 := .close 15 0x87a187418490984071848174408184718490984084a78173807387a1a471
private theorem box27686_25_gram1250_checked : box27686_25_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1249_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1250_run (by decide +kernel)

private def box27686_25_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1249_right.bind (run row27686Orientation.signs 26 0x87418490819391838173807387a140819871847197318731903184909174819397839173981091749783983084a7807387a1a471))).map Grid.toRows)
private def box27686_25_gram1251_run0 : Option (Grid 12) := box27686_25_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1251_run0_eq : (box27686_25_gram1249_right.bind (run row27686Orientation.signs 26 0x87418490819391838173807387a140819871847197318731903184909174819397839173981091749783983084a7807387a1a471)) = box27686_25_gram1251_run0 := by decide +kernel

private theorem box27686_25_gram1251_run : box27686_25_gram1249_right.bind (run row27686Orientation.signs 26 0x87418490819391838173807387a140819871847197318731903184909174819397839173981091749783983084a7807387a1a471) = box27686_25_gram1251_run0 :=
  box27686_25_gram1251_run0_eq

def box27686_25_gram1251 : Tree 12 := .close 26 0x87418490819391838173807387a140819871847197318731903184909174819397839173981091749783983084a7807387a1a471
private theorem box27686_25_gram1251_checked : box27686_25_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1249_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1251_run (by decide +kernel)

def box27686_25_gram1249 : Tree 12 := .split 2 0x84717031 1 10 (49816930048273) box27686_25_gram1250 box27686_25_gram1251
theorem box27686_25_gram1249_checked : box27686_25_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1248_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1249_run box27686_25_gram1249_left_eq box27686_25_gram1249_right_eq box27686_25_gram1250_checked box27686_25_gram1251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
