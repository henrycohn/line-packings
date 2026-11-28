module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box02.Bounds

/-! # Gram checks for row 12133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram2_right.bind (run row12133Orientation.signs 32 0x402142b021b0b24042b6b084b243b0524381408142504310421064b954b8b598b49864a781b474b14081b7319580b54084b9b498509881b4b1849084408184b954b8b498b1989041403184b9b49891844381))).map Grid.toRows)
private def box12133_2_gram58_run0 : Option (Grid 12) := box12133_2_gram58_run0Rows.map Grid.ofRows
private theorem box12133_2_gram58_run0_eq : (box12133_2_gram2_right.bind (run row12133Orientation.signs 32 0x402142b021b0b24042b6b084b243b0524381408142504310421064b954b8b598b49864a781b474b14081b7319580b54084b9b498509881b4b1849084408184b954b8b498b1989041403184b9b49891844381)) = box12133_2_gram58_run0 := by decide +kernel

private def box12133_2_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_2_gram58_run0.bind (run row12133Orientation.signs 9 0x402142b021b0b24042b6b084b243b0524381))).map Grid.toRows)
private def box12133_2_gram58_run32 : Option (Grid 12) := box12133_2_gram58_run32Rows.map Grid.ofRows
private theorem box12133_2_gram58_run32_eq : (box12133_2_gram58_run0.bind (run row12133Orientation.signs 9 0x402142b021b0b24042b6b084b243b0524381)) = box12133_2_gram58_run32 := by decide +kernel

private theorem box12133_2_gram58_run : box12133_2_gram2_right.bind (run row12133Orientation.signs 41 0x402142b021b0b24042b6b084b243b0524381408142504310421064b954b8b598b49864a781b474b14081b7319580b54084b9b498509881b4b1849084408184b954b8b498b1989041403184b9b49891844381) = box12133_2_gram58_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x402142b021b0b24042b6b084b243b0524381408142504310421064b954b8b598b49864a781b474b14081b7319580b54084b9b498509881b4b1849084408184b954b8b498b1989041403184b9b49891844381 box12133_2_gram58_run0_eq (box12133_2_gram58_run32_eq)

def box12133_2_gram58 : Tree 12 := .close 41 0x402142b021b0b24042b6b084b243b0524381408142504310421064b954b8b598b49864a781b474b14081b7319580b54084b9b498509881b4b1849084408184b954b8b498b1989041403184b9b49891844381
theorem box12133_2_gram58_checked : box12133_2_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12133_2_gram58_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
