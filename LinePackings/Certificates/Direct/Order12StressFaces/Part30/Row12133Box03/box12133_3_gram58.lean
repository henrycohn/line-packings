module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box03.Bounds

/-! # Gram checks for row 12133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram2_right.bind (run row12133Orientation.signs 32 0x402142b021b0b24042b6b084b243b0524381408142504310421084b964b954b8b598b49864a781b450b4b05274b14081b7319580b54084b954b8b498509881b4b184b0849084408184b9b498b1989041403184b9b49891844381))).map Grid.toRows)
private def box12133_3_gram58_run0 : Option (Grid 12) := box12133_3_gram58_run0Rows.map Grid.ofRows
private theorem box12133_3_gram58_run0_eq : (box12133_3_gram2_right.bind (run row12133Orientation.signs 32 0x402142b021b0b24042b6b084b243b0524381408142504310421084b964b954b8b598b49864a781b450b4b05274b14081b7319580b54084b954b8b498509881b4b184b0849084408184b9b498b1989041403184b9b49891844381)) = box12133_3_gram58_run0 := by decide +kernel

private def box12133_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_3_gram58_run0.bind (run row12133Orientation.signs 13 0x402142b021b0b24042b6b084b243b05243814081425043104210))).map Grid.toRows)
private def box12133_3_gram58_run32 : Option (Grid 12) := box12133_3_gram58_run32Rows.map Grid.ofRows
private theorem box12133_3_gram58_run32_eq : (box12133_3_gram58_run0.bind (run row12133Orientation.signs 13 0x402142b021b0b24042b6b084b243b05243814081425043104210)) = box12133_3_gram58_run32 := by decide +kernel

private theorem box12133_3_gram58_run : box12133_3_gram2_right.bind (run row12133Orientation.signs 45 0x402142b021b0b24042b6b084b243b0524381408142504310421084b964b954b8b598b49864a781b450b4b05274b14081b7319580b54084b954b8b498509881b4b184b0849084408184b9b498b1989041403184b9b49891844381) = box12133_3_gram58_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x402142b021b0b24042b6b084b243b0524381408142504310421084b964b954b8b598b49864a781b450b4b05274b14081b7319580b54084b954b8b498509881b4b184b0849084408184b9b498b1989041403184b9b49891844381 box12133_3_gram58_run0_eq (box12133_3_gram58_run32_eq)

def box12133_3_gram58 : Tree 12 := .close 45 0x402142b021b0b24042b6b084b243b0524381408142504310421084b964b954b8b598b49864a781b450b4b05274b14081b7319580b54084b954b8b498509881b4b184b0849084408184b9b498b1989041403184b9b49891844381
theorem box12133_3_gram58_checked : box12133_3_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_3_gram58_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
