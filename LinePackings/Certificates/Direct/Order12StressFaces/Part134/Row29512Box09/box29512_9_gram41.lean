module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box09.Bounds

/-! # Gram checks for row 29512 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram40_left.bind (run row29512Orientation.signs 32 0xa780a7408740a098a97480939083947397818371907183a581a4853085a683a5a68583718541504184708540a14081a4a374a07454a350a3a14081408130a784a374a074978283708740a784a082847087408720))).map Grid.toRows)
private def box29512_9_gram41_run0 : Option (Grid 12) := box29512_9_gram41_run0Rows.map Grid.ofRows
private theorem box29512_9_gram41_run0_eq : (box29512_9_gram40_left.bind (run row29512Orientation.signs 32 0xa780a7408740a098a97480939083947397818371907183a581a4853085a683a5a68583718541504184708540a14081a4a374a07454a350a3a14081408130a784a374a074978283708740a784a082847087408720)) = box29512_9_gram41_run0 := by decide +kernel

private def box29512_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_9_gram41_run0.bind (run row29512Orientation.signs 10 0xa780a7408740a098a97480939083947397818371))).map Grid.toRows)
private def box29512_9_gram41_run32 : Option (Grid 12) := box29512_9_gram41_run32Rows.map Grid.ofRows
private theorem box29512_9_gram41_run32_eq : (box29512_9_gram41_run0.bind (run row29512Orientation.signs 10 0xa780a7408740a098a97480939083947397818371)) = box29512_9_gram41_run32 := by decide +kernel

private theorem box29512_9_gram41_run : box29512_9_gram40_left.bind (run row29512Orientation.signs 42 0xa780a7408740a098a97480939083947397818371907183a581a4853085a683a5a68583718541504184708540a14081a4a374a07454a350a3a14081408130a784a374a074978283708740a784a082847087408720) = box29512_9_gram41_run32 :=
  run_from_eq row29512Orientation.signs 32 10 0xa780a7408740a098a97480939083947397818371907183a581a4853085a683a5a68583718541504184708540a14081a4a374a07454a350a3a14081408130a784a374a074978283708740a784a082847087408720 box29512_9_gram41_run0_eq (box29512_9_gram41_run32_eq)

def box29512_9_gram41 : Tree 12 := .close 42 0xa780a7408740a098a97480939083947397818371907183a581a4853085a683a5a68583718541504184708540a14081a4a374a07454a350a3a14081408130a784a374a074978283708740a784a082847087408720
theorem box29512_9_gram41_checked : box29512_9_gram41.checkToFrom row29512Orientation.signs (fun _ => false) box29512_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box29512_9_gram41_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
