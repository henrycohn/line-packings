module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram102_right.bind (run row12184Orientation.signs 8 0xa07550a2a052a250a0755062a0526075))).map Grid.toRows)
private def box12184_15_gram130_run0 : Option (Grid 12) := box12184_15_gram130_run0Rows.map Grid.ofRows
private theorem box12184_15_gram130_run0_eq : (box12184_15_gram102_right.bind (run row12184Orientation.signs 8 0xa07550a2a052a250a0755062a0526075)) = box12184_15_gram130_run0 := by decide +kernel

private theorem box12184_15_gram130_run : box12184_15_gram102_right.bind (run row12184Orientation.signs 8 0xa07550a2a052a250a0755062a0526075) = box12184_15_gram130_run0 :=
  box12184_15_gram130_run0_eq

def box12184_15_gram130 : Tree 12 := .close 8 0xa07550a2a052a250a0755062a0526075
theorem box12184_15_gram130_checked : box12184_15_gram130.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram130_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
