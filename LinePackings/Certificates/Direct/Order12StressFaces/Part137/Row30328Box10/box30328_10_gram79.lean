module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram43_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75))).map Grid.toRows)
private def box30328_10_gram79_run0 : Option (Grid 12) := box30328_10_gram79_run0Rows.map Grid.ofRows
private theorem box30328_10_gram79_run0_eq : (box30328_10_gram43_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75)) = box30328_10_gram79_run0 := by decide +kernel

private theorem box30328_10_gram79_run : box30328_10_gram43_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75) = box30328_10_gram79_run0 :=
  box30328_10_gram79_run0_eq

private def box30328_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram79_run0 0 0 0 7 (159110724029403) false).map Grid.toRows)
private def box30328_10_gram79_left : Option (Grid 12) := box30328_10_gram79_leftRows.map Grid.ofRows
private theorem box30328_10_gram79_left_eq : splitChild? row30328Orientation.signs box30328_10_gram79_run0 0 0 0 7 (159110724029403) false = box30328_10_gram79_left := by decide +kernel

private def box30328_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram79_run0 0 0 0 7 (159110724029403) true).map Grid.toRows)
private def box30328_10_gram79_right : Option (Grid 12) := box30328_10_gram79_rightRows.map Grid.ofRows
private theorem box30328_10_gram79_right_eq : splitChild? row30328Orientation.signs box30328_10_gram79_run0 0 0 0 7 (159110724029403) true = box30328_10_gram79_right := by decide +kernel

private def box30328_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram79_left.bind (run row30328Orientation.signs 13 0x857375805320321053b7b3a7ba75807375803180875080738750))).map Grid.toRows)
private def box30328_10_gram80_run0 : Option (Grid 12) := box30328_10_gram80_run0Rows.map Grid.ofRows
private theorem box30328_10_gram80_run0_eq : (box30328_10_gram79_left.bind (run row30328Orientation.signs 13 0x857375805320321053b7b3a7ba75807375803180875080738750)) = box30328_10_gram80_run0 := by decide +kernel

private theorem box30328_10_gram80_run : box30328_10_gram79_left.bind (run row30328Orientation.signs 13 0x857375805320321053b7b3a7ba75807375803180875080738750) = box30328_10_gram80_run0 :=
  box30328_10_gram80_run0_eq

def box30328_10_gram80 : Tree 12 := .close 13 0x857375805320321053b7b3a7ba75807375803180875080738750
private theorem box30328_10_gram80_checked : box30328_10_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram80_run (by decide +kernel)

private def box30328_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram79_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a37272a6a67232707230))).map Grid.toRows)
private def box30328_10_gram81_run0 : Option (Grid 12) := box30328_10_gram81_run0Rows.map Grid.ofRows
private theorem box30328_10_gram81_run0_eq : (box30328_10_gram79_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a37272a6a67232707230)) = box30328_10_gram81_run0 := by decide +kernel

private theorem box30328_10_gram81_run : box30328_10_gram79_right.bind (run row30328Orientation.signs 9 0xa2733270723032a7a37272a6a67232707230) = box30328_10_gram81_run0 :=
  box30328_10_gram81_run0_eq

def box30328_10_gram81 : Tree 12 := .close 9 0xa2733270723032a7a37272a6a67232707230
private theorem box30328_10_gram81_checked : box30328_10_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram79_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram81_run (by decide +kernel)

def box30328_10_gram79 : Tree 12 := .split 5 0x72a68073a6b787b5ba75 0 7 (159110724029403) box30328_10_gram80 box30328_10_gram81
theorem box30328_10_gram79_checked : box30328_10_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram79_run box30328_10_gram79_left_eq box30328_10_gram79_right_eq box30328_10_gram80_checked box30328_10_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
