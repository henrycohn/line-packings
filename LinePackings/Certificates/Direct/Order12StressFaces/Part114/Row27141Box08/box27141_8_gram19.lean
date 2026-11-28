module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box08.Bounds

/-! # Gram checks for row 27141 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram18_left.bind (run row27141Orientation.signs 14 0x8493936493a6a964863164a061406310a04163a460a4a694a1646041))).map Grid.toRows)
private def box27141_8_gram19_run0 : Option (Grid 12) := box27141_8_gram19_run0Rows.map Grid.ofRows
private theorem box27141_8_gram19_run0_eq : (box27141_8_gram18_left.bind (run row27141Orientation.signs 14 0x8493936493a6a964863164a061406310a04163a460a4a694a1646041)) = box27141_8_gram19_run0 := by decide +kernel

private theorem box27141_8_gram19_run : box27141_8_gram18_left.bind (run row27141Orientation.signs 14 0x8493936493a6a964863164a061406310a04163a460a4a694a1646041) = box27141_8_gram19_run0 :=
  box27141_8_gram19_run0_eq

private def box27141_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram19_run0 0 0 4 6 (-100586091316991) false).map Grid.toRows)
private def box27141_8_gram19_left : Option (Grid 12) := box27141_8_gram19_leftRows.map Grid.ofRows
private theorem box27141_8_gram19_left_eq : splitChild? row27141Orientation.signs box27141_8_gram19_run0 0 0 4 6 (-100586091316991) false = box27141_8_gram19_left := by decide +kernel

private def box27141_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram19_run0 0 0 4 6 (-100586091316991) true).map Grid.toRows)
private def box27141_8_gram19_right : Option (Grid 12) := box27141_8_gram19_rightRows.map Grid.ofRows
private theorem box27141_8_gram19_right_eq : splitChild? row27141Orientation.signs box27141_8_gram19_run0 0 0 4 6 (-100586091316991) true = box27141_8_gram19_right := by decide +kernel

private def box27141_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram19_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram20_run0 : Option (Grid 12) := box27141_8_gram20_run0Rows.map Grid.ofRows
private theorem box27141_8_gram20_run0_eq : (box27141_8_gram19_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram20_run0 := by decide +kernel

private theorem box27141_8_gram20_run : box27141_8_gram19_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram20_run0 :=
  box27141_8_gram20_run0_eq

def box27141_8_gram20 : Tree 12 := .close 1 0x6041
private theorem box27141_8_gram20_checked : box27141_8_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram20_run (by decide +kernel)

private def box27141_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram19_right.bind (run row27141Orientation.signs 16 0x86948463a89186948463869454a384638694a3648463984386946394a9649364))).map Grid.toRows)
private def box27141_8_gram21_run0 : Option (Grid 12) := box27141_8_gram21_run0Rows.map Grid.ofRows
private theorem box27141_8_gram21_run0_eq : (box27141_8_gram19_right.bind (run row27141Orientation.signs 16 0x86948463a89186948463869454a384638694a3648463984386946394a9649364)) = box27141_8_gram21_run0 := by decide +kernel

private theorem box27141_8_gram21_run : box27141_8_gram19_right.bind (run row27141Orientation.signs 16 0x86948463a89186948463869454a384638694a3648463984386946394a9649364) = box27141_8_gram21_run0 :=
  box27141_8_gram21_run0_eq

private def box27141_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram21_run0 0 0 1 6 (136974455951927) false).map Grid.toRows)
private def box27141_8_gram21_left : Option (Grid 12) := box27141_8_gram21_leftRows.map Grid.ofRows
private theorem box27141_8_gram21_left_eq : splitChild? row27141Orientation.signs box27141_8_gram21_run0 0 0 1 6 (136974455951927) false = box27141_8_gram21_left := by decide +kernel

private def box27141_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_8_gram21_run0 0 0 1 6 (136974455951927) true).map Grid.toRows)
private def box27141_8_gram21_right : Option (Grid 12) := box27141_8_gram21_rightRows.map Grid.ofRows
private theorem box27141_8_gram21_right_eq : splitChild? row27141Orientation.signs box27141_8_gram21_run0 0 0 1 6 (136974455951927) true = box27141_8_gram21_right := by decide +kernel

private def box27141_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram21_left.bind (run row27141Orientation.signs 24 0xa273a263a65363a273828261634153216120321082a72165869452a38463a2635263534132a0a2875461826186312160))).map Grid.toRows)
private def box27141_8_gram22_run0 : Option (Grid 12) := box27141_8_gram22_run0Rows.map Grid.ofRows
private theorem box27141_8_gram22_run0_eq : (box27141_8_gram21_left.bind (run row27141Orientation.signs 24 0xa273a263a65363a273828261634153216120321082a72165869452a38463a2635263534132a0a2875461826186312160)) = box27141_8_gram22_run0 := by decide +kernel

private theorem box27141_8_gram22_run : box27141_8_gram21_left.bind (run row27141Orientation.signs 24 0xa273a263a65363a273828261634153216120321082a72165869452a38463a2635263534132a0a2875461826186312160) = box27141_8_gram22_run0 :=
  box27141_8_gram22_run0_eq

def box27141_8_gram22 : Tree 12 := .close 24 0xa273a263a65363a273828261634153216120321082a72165869452a38463a2635263534132a0a2875461826186312160
private theorem box27141_8_gram22_checked : box27141_8_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box27141_8_gram22_run (by decide +kernel)

private def box27141_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_8_gram21_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_8_gram23_run0 : Option (Grid 12) := box27141_8_gram23_run0Rows.map Grid.ofRows
private theorem box27141_8_gram23_run0_eq : (box27141_8_gram21_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_8_gram23_run0 := by decide +kernel

private theorem box27141_8_gram23_run : box27141_8_gram21_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_8_gram23_run0 :=
  box27141_8_gram23_run0_eq

def box27141_8_gram23 : Tree 12 := .close 1 0x6041
private theorem box27141_8_gram23_checked : box27141_8_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27141_8_gram23_run (by decide +kernel)

def box27141_8_gram21 : Tree 12 := .split 16 0x86948463a89186948463869454a384638694a3648463984386946394a9649364 1 6 (136974455951927) box27141_8_gram22 box27141_8_gram23
private theorem box27141_8_gram21_checked : box27141_8_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27141_8_gram21_run box27141_8_gram21_left_eq box27141_8_gram21_right_eq box27141_8_gram22_checked box27141_8_gram23_checked

def box27141_8_gram19 : Tree 12 := .split 14 0x8493936493a6a964863164a061406310a04163a460a4a694a1646041 4 6 (-100586091316991) box27141_8_gram20 box27141_8_gram21
theorem box27141_8_gram19_checked : box27141_8_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_8_gram19_run box27141_8_gram19_left_eq box27141_8_gram19_right_eq box27141_8_gram20_checked box27141_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
