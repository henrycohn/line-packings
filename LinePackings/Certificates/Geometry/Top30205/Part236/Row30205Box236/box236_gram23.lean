module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part236.Row30205Box236.Bounds

/-! # Gram and frame checks on coherence interval 236
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box236_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram22_left.bind (run signs 32 0xa962a2b0ba70a9b692b6b296b096ba86a286a894a964825460b370838673706398538653645395436582a072806290526032b091a05165315431b2a0ba70a9709830923031208210))).map Grid.toRows)
private def box236_gram23_run0 : Option (Grid 12) := box236_gram23_run0Rows.map Grid.ofRows
private theorem box236_gram23_run0_eq : (box236_gram22_left.bind (run signs 32 0xa962a2b0ba70a9b692b6b296b096ba86a286a894a964825460b370838673706398538653645395436582a072806290526032b091a05165315431b2a0ba70a9709830923031208210)) = box236_gram23_run0 := by decide +kernel

private def box236_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box236_gram23_run0.bind (run signs 4 0xa962a2b0ba70a9b6))).map Grid.toRows)
private def box236_gram23_run32 : Option (Grid 12) := box236_gram23_run32Rows.map Grid.ofRows
private theorem box236_gram23_run32_eq : (box236_gram23_run0.bind (run signs 4 0xa962a2b0ba70a9b6)) = box236_gram23_run32 := by decide +kernel

private theorem box236_gram23_run : box236_gram22_left.bind (run signs 36 0xa962a2b0ba70a9b692b6b296b096ba86a286a894a964825460b370838673706398538653645395436582a072806290526032b091a05165315431b2a0ba70a9709830923031208210) = box236_gram23_run32 :=
  run_from_eq signs 32 4 0xa962a2b0ba70a9b692b6b296b096ba86a286a894a964825460b370838673706398538653645395436582a072806290526032b091a05165315431b2a0ba70a9709830923031208210 box236_gram23_run0_eq (box236_gram23_run32_eq)

def box236_gram23 : Tree 12 := .close 36 0xa962a2b0ba70a9b692b6b296b096ba86a286a894a964825460b370838673706398538653645395436582a072806290526032b091a05165315431b2a0ba70a9709830923031208210
theorem box236_gram23_checked : box236_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds236) box236_gram22_left = true :=
  Tree.checkToFrom_close_eq box236_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
