module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box14.Bounds

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram2_left.bind (run row17479Orientation.signs 20 0xa5b495b4b9a4ba51a051b5419460a5b4a1b4b154ba514051b5414031431051b4b154a154b5814051))).map Grid.toRows)
private def box17479_14_gram3_run0 : Option (Grid 12) := box17479_14_gram3_run0Rows.map Grid.ofRows
private theorem box17479_14_gram3_run0_eq : (box17479_14_gram2_left.bind (run row17479Orientation.signs 20 0xa5b495b4b9a4ba51a051b5419460a5b4a1b4b154ba514051b5414031431051b4b154a154b5814051)) = box17479_14_gram3_run0 := by decide +kernel

private theorem box17479_14_gram3_run : box17479_14_gram2_left.bind (run row17479Orientation.signs 20 0xa5b495b4b9a4ba51a051b5419460a5b4a1b4b154ba514051b5414031431051b4b154a154b5814051) = box17479_14_gram3_run0 :=
  box17479_14_gram3_run0_eq

private def box17479_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram3_run0 0 0 0 5 (74288966524605) false).map Grid.toRows)
private def box17479_14_gram3_left : Option (Grid 12) := box17479_14_gram3_leftRows.map Grid.ofRows
private theorem box17479_14_gram3_left_eq : splitChild? row17479Orientation.signs box17479_14_gram3_run0 0 0 0 5 (74288966524605) false = box17479_14_gram3_left := by decide +kernel

private def box17479_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram3_run0 0 0 0 5 (74288966524605) true).map Grid.toRows)
private def box17479_14_gram3_right : Option (Grid 12) := box17479_14_gram3_rightRows.map Grid.ofRows
private theorem box17479_14_gram3_right_eq : splitChild? row17479Orientation.signs box17479_14_gram3_run0 0 0 0 5 (74288966524605) true = box17479_14_gram3_right := by decide +kernel

private def box17479_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram3_left.bind (run row17479Orientation.signs 23 0xb921b9a0b2a092a0a2902130b9203210b9a797a5b0a590a5b295a2952195a0959265b054a05195a0956021502130))).map Grid.toRows)
private def box17479_14_gram4_run0 : Option (Grid 12) := box17479_14_gram4_run0Rows.map Grid.ofRows
private theorem box17479_14_gram4_run0_eq : (box17479_14_gram3_left.bind (run row17479Orientation.signs 23 0xb921b9a0b2a092a0a2902130b9203210b9a797a5b0a590a5b295a2952195a0959265b054a05195a0956021502130)) = box17479_14_gram4_run0 := by decide +kernel

private theorem box17479_14_gram4_run : box17479_14_gram3_left.bind (run row17479Orientation.signs 23 0xb921b9a0b2a092a0a2902130b9203210b9a797a5b0a590a5b295a2952195a0959265b054a05195a0956021502130) = box17479_14_gram4_run0 :=
  box17479_14_gram4_run0_eq

def box17479_14_gram4 : Tree 12 := .close 23 0xb921b9a0b2a092a0a2902130b9203210b9a797a5b0a590a5b295a2952195a0959265b054a05195a0956021502130
private theorem box17479_14_gram4_checked : box17479_14_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box17479_14_gram4_run (by decide +kernel)

private def box17479_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram3_right.bind (run row17479Orientation.signs 9 0xa06550414031a69043106052405140314310))).map Grid.toRows)
private def box17479_14_gram5_run0 : Option (Grid 12) := box17479_14_gram5_run0Rows.map Grid.ofRows
private theorem box17479_14_gram5_run0_eq : (box17479_14_gram3_right.bind (run row17479Orientation.signs 9 0xa06550414031a69043106052405140314310)) = box17479_14_gram5_run0 := by decide +kernel

private theorem box17479_14_gram5_run : box17479_14_gram3_right.bind (run row17479Orientation.signs 9 0xa06550414031a69043106052405140314310) = box17479_14_gram5_run0 :=
  box17479_14_gram5_run0_eq

def box17479_14_gram5 : Tree 12 := .close 9 0xa06550414031a69043106052405140314310
private theorem box17479_14_gram5_checked : box17479_14_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box17479_14_gram5_run (by decide +kernel)

def box17479_14_gram3 : Tree 12 := .split 20 0xa5b495b4b9a4ba51a051b5419460a5b4a1b4b154ba514051b5414031431051b4b154a154b5814051 0 5 (74288966524605) box17479_14_gram4 box17479_14_gram5
theorem box17479_14_gram3_checked : box17479_14_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box17479_14_gram3_run box17479_14_gram3_left_eq box17479_14_gram3_right_eq box17479_14_gram4_checked box17479_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
