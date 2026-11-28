module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_7_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram342_right.bind (run row27031Orientation.signs 32 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051504132a0a4302130a120a04354a1a45132a0a4302130a1203210a043a4512130a120321032a021303210a043a45132a0a120a043a4512130a1203210213032a0))).map Grid.toRows)
private def box27031_7_gram452_run0 : Option (Grid 12) := box27031_7_gram452_run0Rows.map Grid.ofRows
private theorem box27031_7_gram452_run0_eq : (box27031_7_gram342_right.bind (run row27031Orientation.signs 32 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051504132a0a4302130a120a04354a1a45132a0a4302130a1203210a043a4512130a120321032a021303210a043a45132a0a120a043a4512130a1203210213032a0)) = box27031_7_gram452_run0 := by decide +kernel

private def box27031_7_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram452_run0.bind (run row27031Orientation.signs 26 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051))).map Grid.toRows)
private def box27031_7_gram452_run32 : Option (Grid 12) := box27031_7_gram452_run32Rows.map Grid.ofRows
private theorem box27031_7_gram452_run32_eq : (box27031_7_gram452_run0.bind (run row27031Orientation.signs 26 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051)) = box27031_7_gram452_run32 := by decide +kernel

private theorem box27031_7_gram452_run : box27031_7_gram342_right.bind (run row27031Orientation.signs 58 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051504132a0a4302130a120a04354a1a45132a0a4302130a1203210a043a4512130a120321032a021303210a043a45132a0a120a043a4512130a1203210213032a0) = box27031_7_gram452_run32 :=
  run_from_eq row27031Orientation.signs 32 26 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051504132a0a4302130a120a04354a1a45132a0a4302130a1203210a043a4512130a120321032a021303210a043a45132a0a120a043a4512130a1203210213032a0 box27031_7_gram452_run0_eq (box27031_7_gram452_run32_eq)

private def box27031_7_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram452_run32 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27031_7_gram452_left : Option (Grid 12) := box27031_7_gram452_leftRows.map Grid.ofRows
private theorem box27031_7_gram452_left_eq : splitChild? row27031Orientation.signs box27031_7_gram452_run32 0 0 4 7 (-113944985933378) false = box27031_7_gram452_left := by decide +kernel

private def box27031_7_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram452_run32 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27031_7_gram452_right : Option (Grid 12) := box27031_7_gram452_rightRows.map Grid.ofRows
private theorem box27031_7_gram452_right_eq : splitChild? row27031Orientation.signs box27031_7_gram452_run32 0 0 4 7 (-113944985933378) true = box27031_7_gram452_right := by decide +kernel

private def box27031_7_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram452_left.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430))).map Grid.toRows)
private def box27031_7_gram453_run0 : Option (Grid 12) := box27031_7_gram453_run0Rows.map Grid.ofRows
private theorem box27031_7_gram453_run0_eq : (box27031_7_gram452_left.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430)) = box27031_7_gram453_run0 := by decide +kernel

private theorem box27031_7_gram453_run : box27031_7_gram452_left.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430) = box27031_7_gram453_run0 :=
  box27031_7_gram453_run0_eq

def box27031_7_gram453 : Tree 12 := .close 7 0x40a550a454a1a45154a0a140a430
private theorem box27031_7_gram453_checked : box27031_7_gram453.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram452_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram453_run (by decide +kernel)

private def box27031_7_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram452_right.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430))).map Grid.toRows)
private def box27031_7_gram454_run0 : Option (Grid 12) := box27031_7_gram454_run0Rows.map Grid.ofRows
private theorem box27031_7_gram454_run0_eq : (box27031_7_gram452_right.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430)) = box27031_7_gram454_run0 := by decide +kernel

private theorem box27031_7_gram454_run : box27031_7_gram452_right.bind (run row27031Orientation.signs 7 0x40a550a454a1a45154a0a140a430) = box27031_7_gram454_run0 :=
  box27031_7_gram454_run0_eq

def box27031_7_gram454 : Tree 12 := .close 7 0x40a550a454a1a45154a0a140a430
private theorem box27031_7_gram454_checked : box27031_7_gram454.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram452_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram454_run (by decide +kernel)

def box27031_7_gram452 : Tree 12 := .split 58 0xa451a05150212130a120321052a332a0a340a2302130a451a051504132a0a120321054a1a0515041a4302130a120321054a1a051504132a0a4302130a120a04354a1a45132a0a4302130a1203210a043a4512130a120321032a021303210a043a45132a0a120a043a4512130a1203210213032a0 4 7 (-113944985933378) box27031_7_gram453 box27031_7_gram454
theorem box27031_7_gram452_checked : box27031_7_gram452.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram342_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram452_run box27031_7_gram452_left_eq box27031_7_gram452_right_eq box27031_7_gram453_checked box27031_7_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
