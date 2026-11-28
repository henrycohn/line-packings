module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram70_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7b6a7b0a797a6b0a570a5a675b375a07580a350a2a052605240a1a8b0b3605360a250a630a1306520b0a7b0a570a56375a0755062a05260526370652060756052))).map Grid.toRows)
private def box12184_12_gram92_run0 : Option (Grid 12) := box12184_12_gram92_run0Rows.map Grid.ofRows
private theorem box12184_12_gram92_run0_eq : (box12184_12_gram70_right.bind (run row12184Orientation.signs 32 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7b6a7b0a797a6b0a570a5a675b375a07580a350a2a052605240a1a8b0b3605360a250a630a1306520b0a7b0a570a56375a0755062a05260526370652060756052)) = box12184_12_gram92_run0 := by decide +kernel

private def box12184_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram92_run0.bind (run row12184Orientation.signs 19 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7))).map Grid.toRows)
private def box12184_12_gram92_run32 : Option (Grid 12) := box12184_12_gram92_run32Rows.map Grid.ofRows
private theorem box12184_12_gram92_run32_eq : (box12184_12_gram92_run0.bind (run row12184Orientation.signs 19 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7)) = box12184_12_gram92_run32 := by decide +kernel

private theorem box12184_12_gram92_run : box12184_12_gram70_right.bind (run row12184Orientation.signs 51 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7b6a7b0a797a6b0a570a5a675b375a07580a350a2a052605240a1a8b0b3605360a250a630a1306520b0a7b0a570a56375a0755062a05260526370652060756052) = box12184_12_gram92_run32 :=
  run_from_eq row12184Orientation.signs 32 19 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7b6a7b0a797a6b0a570a5a675b375a07580a350a2a052605240a1a8b0b3605360a250a630a1306520b0a7b0a570a56375a0755062a05260526370652060756052 box12184_12_gram92_run0_eq (box12184_12_gram92_run32_eq)

def box12184_12_gram92 : Tree 12 := .close 51 0xb6406498b6a78496b0a5a675a07550a2605240a186b064b0b4a084a0a130652086b9a3b7b9a7b6a7b0a797a6b0a570a5a675b375a07580a350a2a052605240a1a8b0b3605360a250a630a1306520b0a7b0a570a56375a0755062a05260526370652060756052
theorem box12184_12_gram92_checked : box12184_12_gram92.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram92_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
