module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Box15.Bounds

/-! # Gram checks for row 17457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17457_15_gram18_run : box17457_15_gram2_right.bind (run row17457Orientation.signs 0 0x0) = box17457_15_gram2_right :=
  run_from_zero row17457Orientation.signs 0 box17457_15_gram2_right

private def box17457_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram2_right 0 0 3 5 (-70065270239198) false).map Grid.toRows)
private def box17457_15_gram18_left : Option (Grid 12) := box17457_15_gram18_leftRows.map Grid.ofRows
private theorem box17457_15_gram18_left_eq : splitChild? row17457Orientation.signs box17457_15_gram2_right 0 0 3 5 (-70065270239198) false = box17457_15_gram18_left := by decide +kernel

private def box17457_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram2_right 0 0 3 5 (-70065270239198) true).map Grid.toRows)
private def box17457_15_gram18_right : Option (Grid 12) := box17457_15_gram18_rightRows.map Grid.ofRows
private theorem box17457_15_gram18_right_eq : splitChild? row17457Orientation.signs box17457_15_gram2_right 0 0 3 5 (-70065270239198) true = box17457_15_gram18_right := by decide +kernel

private def box17457_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_gram18_left.bind (run row17457Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box17457_15_gram19_run0 : Option (Grid 12) := box17457_15_gram19_run0Rows.map Grid.ofRows
private theorem box17457_15_gram19_run0_eq : (box17457_15_gram18_left.bind (run row17457Orientation.signs 2 0x30414053)) = box17457_15_gram19_run0 := by decide +kernel

private theorem box17457_15_gram19_run : box17457_15_gram18_left.bind (run row17457Orientation.signs 2 0x30414053) = box17457_15_gram19_run0 :=
  box17457_15_gram19_run0_eq

def box17457_15_gram19 : Tree 12 := .close 2 0x30414053
private theorem box17457_15_gram19_checked : box17457_15_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box17457_15_gram19_run (by decide +kernel)

private def box17457_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_gram18_right.bind (run row17457Orientation.signs 2 0x53989853))).map Grid.toRows)
private def box17457_15_gram20_run0 : Option (Grid 12) := box17457_15_gram20_run0Rows.map Grid.ofRows
private theorem box17457_15_gram20_run0_eq : (box17457_15_gram18_right.bind (run row17457Orientation.signs 2 0x53989853)) = box17457_15_gram20_run0 := by decide +kernel

private theorem box17457_15_gram20_run : box17457_15_gram18_right.bind (run row17457Orientation.signs 2 0x53989853) = box17457_15_gram20_run0 :=
  box17457_15_gram20_run0_eq

def box17457_15_gram20 : Tree 12 := .close 2 0x53989853
private theorem box17457_15_gram20_checked : box17457_15_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box17457_15_gram20_run (by decide +kernel)

def box17457_15_gram18 : Tree 12 := .split 0 0x0 3 5 (-70065270239198) box17457_15_gram19 box17457_15_gram20
theorem box17457_15_gram18_checked : box17457_15_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_15_gram18_run box17457_15_gram18_left_eq box17457_15_gram18_right_eq box17457_15_gram19_checked box17457_15_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
