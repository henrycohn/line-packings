module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_5_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram344_right.bind (run row27031Orientation.signs 5 0xa12070a2213032a0a230))).map Grid.toRows)
private def box27031_5_gram448_run0 : Option (Grid 12) := box27031_5_gram448_run0Rows.map Grid.ofRows
private theorem box27031_5_gram448_run0_eq : (box27031_5_gram344_right.bind (run row27031Orientation.signs 5 0xa12070a2213032a0a230)) = box27031_5_gram448_run0 := by decide +kernel

private theorem box27031_5_gram448_run : box27031_5_gram344_right.bind (run row27031Orientation.signs 5 0xa12070a2213032a0a230) = box27031_5_gram448_run0 :=
  box27031_5_gram448_run0_eq

private def box27031_5_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram448_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27031_5_gram448_left : Option (Grid 12) := box27031_5_gram448_leftRows.map Grid.ofRows
private theorem box27031_5_gram448_left_eq : splitChild? row27031Orientation.signs box27031_5_gram448_run0 0 0 4 7 (-112494026408898) false = box27031_5_gram448_left := by decide +kernel

private def box27031_5_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram448_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27031_5_gram448_right : Option (Grid 12) := box27031_5_gram448_rightRows.map Grid.ofRows
private theorem box27031_5_gram448_right_eq : splitChild? row27031Orientation.signs box27031_5_gram448_run0 0 0 4 7 (-112494026408898) true = box27031_5_gram448_right := by decide +kernel

private def box27031_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram448_left.bind (run row27031Orientation.signs 30 0x40a550a454a1a45154a0a140a430a451a0515041a14054a1a451a051a430a120a05150412130321054a132a0a140a4302130a04332a0a497a043a470))).map Grid.toRows)
private def box27031_5_gram449_run0 : Option (Grid 12) := box27031_5_gram449_run0Rows.map Grid.ofRows
private theorem box27031_5_gram449_run0_eq : (box27031_5_gram448_left.bind (run row27031Orientation.signs 30 0x40a550a454a1a45154a0a140a430a451a0515041a14054a1a451a051a430a120a05150412130321054a132a0a140a4302130a04332a0a497a043a470)) = box27031_5_gram449_run0 := by decide +kernel

private theorem box27031_5_gram449_run : box27031_5_gram448_left.bind (run row27031Orientation.signs 30 0x40a550a454a1a45154a0a140a430a451a0515041a14054a1a451a051a430a120a05150412130321054a132a0a140a4302130a04332a0a497a043a470) = box27031_5_gram449_run0 :=
  box27031_5_gram449_run0_eq

def box27031_5_gram449 : Tree 12 := .close 30 0x40a550a454a1a45154a0a140a430a451a0515041a14054a1a451a051a430a120a05150412130321054a132a0a140a4302130a04332a0a497a043a470
private theorem box27031_5_gram449_checked : box27031_5_gram449.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram448_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram449_run (by decide +kernel)

private theorem box27031_5_gram450_run : box27031_5_gram448_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram448_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram448_right

private def box27031_5_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram448_right 0 0 0 10 (125803415172806) false).map Grid.toRows)
private def box27031_5_gram450_left : Option (Grid 12) := box27031_5_gram450_leftRows.map Grid.ofRows
private theorem box27031_5_gram450_left_eq : splitChild? row27031Orientation.signs box27031_5_gram448_right 0 0 0 10 (125803415172806) false = box27031_5_gram450_left := by decide +kernel

private def box27031_5_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram448_right 0 0 0 10 (125803415172806) true).map Grid.toRows)
private def box27031_5_gram450_right : Option (Grid 12) := box27031_5_gram450_rightRows.map Grid.ofRows
private theorem box27031_5_gram450_right_eq : splitChild? row27031Orientation.signs box27031_5_gram448_right 0 0 0 10 (125803415172806) true = box27031_5_gram450_right := by decide +kernel

private def box27031_5_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram450_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430))).map Grid.toRows)
private def box27031_5_gram451_run0 : Option (Grid 12) := box27031_5_gram451_run0Rows.map Grid.ofRows
private theorem box27031_5_gram451_run0_eq : (box27031_5_gram450_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430)) = box27031_5_gram451_run0 := by decide +kernel

private theorem box27031_5_gram451_run : box27031_5_gram450_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430) = box27031_5_gram451_run0 :=
  box27031_5_gram451_run0_eq

def box27031_5_gram451 : Tree 12 := .close 12 0xa051504154a054a1a45150212130a1203210213032a0a430
private theorem box27031_5_gram451_checked : box27031_5_gram451.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram450_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram451_run (by decide +kernel)

private def box27031_5_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram450_right.bind (run row27031Orientation.signs 7 0xa15454a354a1a451a430a320a120))).map Grid.toRows)
private def box27031_5_gram452_run0 : Option (Grid 12) := box27031_5_gram452_run0Rows.map Grid.ofRows
private theorem box27031_5_gram452_run0_eq : (box27031_5_gram450_right.bind (run row27031Orientation.signs 7 0xa15454a354a1a451a430a320a120)) = box27031_5_gram452_run0 := by decide +kernel

private theorem box27031_5_gram452_run : box27031_5_gram450_right.bind (run row27031Orientation.signs 7 0xa15454a354a1a451a430a320a120) = box27031_5_gram452_run0 :=
  box27031_5_gram452_run0_eq

def box27031_5_gram452 : Tree 12 := .close 7 0xa15454a354a1a451a430a320a120
private theorem box27031_5_gram452_checked : box27031_5_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram450_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram452_run (by decide +kernel)

def box27031_5_gram450 : Tree 12 := .split 0 0x0 0 10 (125803415172806) box27031_5_gram451 box27031_5_gram452
private theorem box27031_5_gram450_checked : box27031_5_gram450.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram448_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram450_run box27031_5_gram450_left_eq box27031_5_gram450_right_eq box27031_5_gram451_checked box27031_5_gram452_checked

def box27031_5_gram448 : Tree 12 := .split 5 0xa12070a2213032a0a230 4 7 (-112494026408898) box27031_5_gram449 box27031_5_gram450
theorem box27031_5_gram448_checked : box27031_5_gram448.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram344_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram448_run box27031_5_gram448_left_eq box27031_5_gram448_right_eq box27031_5_gram449_checked box27031_5_gram450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
