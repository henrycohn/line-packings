module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box14.Bounds

/-! # Gram checks for row 27136 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183))).map Grid.toRows)
private def box27136_14_gram4_run0 : Option (Grid 12) := box27136_14_gram4_run0Rows.map Grid.ofRows
private theorem box27136_14_gram4_run0_eq : (box27136_14_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183)) = box27136_14_gram4_run0 := by decide +kernel

private theorem box27136_14_gram4_run : box27136_14_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183) = box27136_14_gram4_run0 :=
  box27136_14_gram4_run0_eq

private def box27136_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram4_run0 0 0 4 7 (-71768533760680) false).map Grid.toRows)
private def box27136_14_gram4_left : Option (Grid 12) := box27136_14_gram4_leftRows.map Grid.ofRows
private theorem box27136_14_gram4_left_eq : splitChild? row27136Orientation.signs box27136_14_gram4_run0 0 0 4 7 (-71768533760680) false = box27136_14_gram4_left := by decide +kernel

private def box27136_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_14_gram4_run0 0 0 4 7 (-71768533760680) true).map Grid.toRows)
private def box27136_14_gram4_right : Option (Grid 12) := box27136_14_gram4_rightRows.map Grid.ofRows
private theorem box27136_14_gram4_right_eq : splitChild? row27136Orientation.signs box27136_14_gram4_run0 0 0 4 7 (-71768533760680) true = box27136_14_gram4_right := by decide +kernel

private def box27136_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram4_left.bind (run row27136Orientation.signs 12 0xa973a94393a7a397938797a4a973937197a471a4a194a974))).map Grid.toRows)
private def box27136_14_gram5_run0 : Option (Grid 12) := box27136_14_gram5_run0Rows.map Grid.ofRows
private theorem box27136_14_gram5_run0_eq : (box27136_14_gram4_left.bind (run row27136Orientation.signs 12 0xa973a94393a7a397938797a4a973937197a471a4a194a974)) = box27136_14_gram5_run0 := by decide +kernel

private theorem box27136_14_gram5_run : box27136_14_gram4_left.bind (run row27136Orientation.signs 12 0xa973a94393a7a397938797a4a973937197a471a4a194a974) = box27136_14_gram5_run0 :=
  box27136_14_gram5_run0_eq

def box27136_14_gram5 : Tree 12 := .close 12 0xa973a94393a7a397938797a4a973937197a471a4a194a974
private theorem box27136_14_gram5_checked : box27136_14_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_14_gram5_run (by decide +kernel)

private def box27136_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_14_gram4_right.bind (run row27136Orientation.signs 10 0x7430732032102197714370437041739893747143))).map Grid.toRows)
private def box27136_14_gram6_run0 : Option (Grid 12) := box27136_14_gram6_run0Rows.map Grid.ofRows
private theorem box27136_14_gram6_run0_eq : (box27136_14_gram4_right.bind (run row27136Orientation.signs 10 0x7430732032102197714370437041739893747143)) = box27136_14_gram6_run0 := by decide +kernel

private theorem box27136_14_gram6_run : box27136_14_gram4_right.bind (run row27136Orientation.signs 10 0x7430732032102197714370437041739893747143) = box27136_14_gram6_run0 :=
  box27136_14_gram6_run0_eq

def box27136_14_gram6 : Tree 12 := .close 10 0x7430732032102197714370437041739893747143
private theorem box27136_14_gram6_checked : box27136_14_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27136_14_gram6_run (by decide +kernel)

def box27136_14_gram4 : Tree 12 := .split 3 0xa97393877183 4 7 (-71768533760680) box27136_14_gram5 box27136_14_gram6
theorem box27136_14_gram4_checked : box27136_14_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_14_gram4_run box27136_14_gram4_left_eq box27136_14_gram4_right_eq box27136_14_gram5_checked box27136_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
