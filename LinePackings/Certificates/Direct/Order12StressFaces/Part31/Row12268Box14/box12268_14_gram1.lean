module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

/-! # Gram checks for row 12268 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram0_left.bind (run row12268Orientation.signs 26 0x321021b932a8b19782b5b28591a4b183a1838173a962213032a8b3a787a6928682b5b28586a3a86363a8a3b782a6a786b386a386))).map Grid.toRows)
private def box12268_14_gram1_run0 : Option (Grid 12) := box12268_14_gram1_run0Rows.map Grid.ofRows
private theorem box12268_14_gram1_run0_eq : (box12268_14_gram0_left.bind (run row12268Orientation.signs 26 0x321021b932a8b19782b5b28591a4b183a1838173a962213032a8b3a787a6928682b5b28586a3a86363a8a3b782a6a786b386a386)) = box12268_14_gram1_run0 := by decide +kernel

private theorem box12268_14_gram1_run : box12268_14_gram0_left.bind (run row12268Orientation.signs 26 0x321021b932a8b19782b5b28591a4b183a1838173a962213032a8b3a787a6928682b5b28586a3a86363a8a3b782a6a786b386a386) = box12268_14_gram1_run0 :=
  box12268_14_gram1_run0_eq

def box12268_14_gram1 : Tree 12 := .close 26 0x321021b932a8b19782b5b28591a4b183a1838173a962213032a8b3a787a6928682b5b28586a3a86363a8a3b782a6a786b386a386
theorem box12268_14_gram1_checked : box12268_14_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
