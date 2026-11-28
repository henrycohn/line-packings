module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_4_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram348_right.bind (run row27031Orientation.signs 2 0x70a2a230))).map Grid.toRows)
private def box27031_4_gram450_run0 : Option (Grid 12) := box27031_4_gram450_run0Rows.map Grid.ofRows
private theorem box27031_4_gram450_run0_eq : (box27031_4_gram348_right.bind (run row27031Orientation.signs 2 0x70a2a230)) = box27031_4_gram450_run0 := by decide +kernel

private theorem box27031_4_gram450_run : box27031_4_gram348_right.bind (run row27031Orientation.signs 2 0x70a2a230) = box27031_4_gram450_run0 :=
  box27031_4_gram450_run0_eq

private def box27031_4_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram450_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box27031_4_gram450_left : Option (Grid 12) := box27031_4_gram450_leftRows.map Grid.ofRows
private theorem box27031_4_gram450_left_eq : splitChild? row27031Orientation.signs box27031_4_gram450_run0 0 0 4 7 (-111770001300544) false = box27031_4_gram450_left := by decide +kernel

private def box27031_4_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram450_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box27031_4_gram450_right : Option (Grid 12) := box27031_4_gram450_rightRows.map Grid.ofRows
private theorem box27031_4_gram450_right_eq : splitChild? row27031Orientation.signs box27031_4_gram450_run0 0 0 4 7 (-111770001300544) true = box27031_4_gram450_right := by decide +kernel

private def box27031_4_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram450_left.bind (run row27031Orientation.signs 31 0xa450541050a4a04354a1a45154a0a140a451a0515041a140a43054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470))).map Grid.toRows)
private def box27031_4_gram451_run0 : Option (Grid 12) := box27031_4_gram451_run0Rows.map Grid.ofRows
private theorem box27031_4_gram451_run0_eq : (box27031_4_gram450_left.bind (run row27031Orientation.signs 31 0xa450541050a4a04354a1a45154a0a140a451a0515041a140a43054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470)) = box27031_4_gram451_run0 := by decide +kernel

private theorem box27031_4_gram451_run : box27031_4_gram450_left.bind (run row27031Orientation.signs 31 0xa450541050a4a04354a1a45154a0a140a451a0515041a140a43054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470) = box27031_4_gram451_run0 :=
  box27031_4_gram451_run0_eq

def box27031_4_gram451 : Tree 12 := .close 31 0xa450541050a4a04354a1a45154a0a140a451a0515041a140a43054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470
private theorem box27031_4_gram451_checked : box27031_4_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram451_run (by decide +kernel)

private theorem box27031_4_gram452_run : box27031_4_gram450_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram450_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram450_right

private def box27031_4_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram450_right 0 0 0 10 (126864089968304) false).map Grid.toRows)
private def box27031_4_gram452_left : Option (Grid 12) := box27031_4_gram452_leftRows.map Grid.ofRows
private theorem box27031_4_gram452_left_eq : splitChild? row27031Orientation.signs box27031_4_gram450_right 0 0 0 10 (126864089968304) false = box27031_4_gram452_left := by decide +kernel

private def box27031_4_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram450_right 0 0 0 10 (126864089968304) true).map Grid.toRows)
private def box27031_4_gram452_right : Option (Grid 12) := box27031_4_gram452_rightRows.map Grid.ofRows
private theorem box27031_4_gram452_right_eq : splitChild? row27031Orientation.signs box27031_4_gram450_right 0 0 0 10 (126864089968304) true = box27031_4_gram452_right := by decide +kernel

private def box27031_4_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram452_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430))).map Grid.toRows)
private def box27031_4_gram453_run0 : Option (Grid 12) := box27031_4_gram453_run0Rows.map Grid.ofRows
private theorem box27031_4_gram453_run0_eq : (box27031_4_gram452_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430)) = box27031_4_gram453_run0 := by decide +kernel

private theorem box27031_4_gram453_run : box27031_4_gram452_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430) = box27031_4_gram453_run0 :=
  box27031_4_gram453_run0_eq

def box27031_4_gram453 : Tree 12 := .close 12 0xa051504154a054a1a45150212130a1203210213032a0a430
private theorem box27031_4_gram453_checked : box27031_4_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram453_run (by decide +kernel)

private def box27031_4_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram452_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120))).map Grid.toRows)
private def box27031_4_gram454_run0 : Option (Grid 12) := box27031_4_gram454_run0Rows.map Grid.ofRows
private theorem box27031_4_gram454_run0_eq : (box27031_4_gram452_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120)) = box27031_4_gram454_run0 := by decide +kernel

private theorem box27031_4_gram454_run : box27031_4_gram452_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120) = box27031_4_gram454_run0 :=
  box27031_4_gram454_run0_eq

def box27031_4_gram454 : Tree 12 := .close 9 0xa15454a3a453a14354a1a451a430a320a120
private theorem box27031_4_gram454_checked : box27031_4_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram452_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram454_run (by decide +kernel)

def box27031_4_gram452 : Tree 12 := .split 0 0x0 0 10 (126864089968304) box27031_4_gram453 box27031_4_gram454
private theorem box27031_4_gram452_checked : box27031_4_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram450_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram452_run box27031_4_gram452_left_eq box27031_4_gram452_right_eq box27031_4_gram453_checked box27031_4_gram454_checked

def box27031_4_gram450 : Tree 12 := .split 2 0x70a2a230 4 7 (-111770001300544) box27031_4_gram451 box27031_4_gram452
theorem box27031_4_gram450_checked : box27031_4_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram348_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram450_run box27031_4_gram450_left_eq box27031_4_gram450_right_eq box27031_4_gram451_checked box27031_4_gram452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
