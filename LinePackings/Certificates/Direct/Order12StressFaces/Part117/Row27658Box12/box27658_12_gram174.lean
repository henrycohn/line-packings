module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram173_left.bind (run row27658Orientation.signs 32 0x65bab5a6b684b593867365738473647276324371534142318621827032702170954071307310b384867361738073763254714371507140717031713073107031327071307310))).map Grid.toRows)
private def box27658_12_gram174_run0 : Option (Grid 12) := box27658_12_gram174_run0Rows.map Grid.ofRows
private theorem box27658_12_gram174_run0_eq : (box27658_12_gram173_left.bind (run row27658Orientation.signs 32 0x65bab5a6b684b593867365738473647276324371534142318621827032702170954071307310b384867361738073763254714371507140717031713073107031327071307310)) = box27658_12_gram174_run0 := by decide +kernel

private def box27658_12_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram174_run0.bind (run row27658Orientation.signs 3 0x65bab5a6b684))).map Grid.toRows)
private def box27658_12_gram174_run32 : Option (Grid 12) := box27658_12_gram174_run32Rows.map Grid.ofRows
private theorem box27658_12_gram174_run32_eq : (box27658_12_gram174_run0.bind (run row27658Orientation.signs 3 0x65bab5a6b684)) = box27658_12_gram174_run32 := by decide +kernel

private theorem box27658_12_gram174_run : box27658_12_gram173_left.bind (run row27658Orientation.signs 35 0x65bab5a6b684b593867365738473647276324371534142318621827032702170954071307310b384867361738073763254714371507140717031713073107031327071307310) = box27658_12_gram174_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x65bab5a6b684b593867365738473647276324371534142318621827032702170954071307310b384867361738073763254714371507140717031713073107031327071307310 box27658_12_gram174_run0_eq (box27658_12_gram174_run32_eq)

def box27658_12_gram174 : Tree 12 := .close 35 0x65bab5a6b684b593867365738473647276324371534142318621827032702170954071307310b384867361738073763254714371507140717031713073107031327071307310
theorem box27658_12_gram174_checked : box27658_12_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram173_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram174_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
