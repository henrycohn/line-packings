module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram223_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_9_gram263_run0 : Option (Grid 12) := box12133_9_gram263_run0Rows.map Grid.ofRows
private theorem box12133_9_gram263_run0_eq : (box12133_9_gram223_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381)) = box12133_9_gram263_run0 := by decide +kernel

private def box12133_9_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram263_run0.bind (run row12133Orientation.signs 1 0xa195))).map Grid.toRows)
private def box12133_9_gram263_run32 : Option (Grid 12) := box12133_9_gram263_run32Rows.map Grid.ofRows
private theorem box12133_9_gram263_run32_eq : (box12133_9_gram263_run0.bind (run row12133Orientation.signs 1 0xa195)) = box12133_9_gram263_run32 := by decide +kernel

private theorem box12133_9_gram263_run : box12133_9_gram223_right.bind (run row12133Orientation.signs 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381) = box12133_9_gram263_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381 box12133_9_gram263_run0_eq (box12133_9_gram263_run32_eq)

def box12133_9_gram263 : Tree 12 := .close 33 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b49580b54084b954b8b4985098ba84b1849184b0849084408184b9b498b1989041403184b9b4984381
theorem box12133_9_gram263_checked : box12133_9_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram223_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram263_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
