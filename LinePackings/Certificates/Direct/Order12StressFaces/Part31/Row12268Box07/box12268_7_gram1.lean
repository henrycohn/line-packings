module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box07.Bounds

/-! # Gram checks for row 12268 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram0_left.bind (run row12268Orientation.signs 32 0xa194a18381a2a9212130321091a4a194a9b291b2a1322130321032a8a3b7a786928682b5b28586a3b1838173213032a8a3b7a78682b5b28586a3a3b782a68796a786b386a386))).map Grid.toRows)
private def box12268_7_gram1_run0 : Option (Grid 12) := box12268_7_gram1_run0Rows.map Grid.ofRows
private theorem box12268_7_gram1_run0_eq : (box12268_7_gram0_left.bind (run row12268Orientation.signs 32 0xa194a18381a2a9212130321091a4a194a9b291b2a1322130321032a8a3b7a786928682b5b28586a3b1838173213032a8a3b7a78682b5b28586a3a3b782a68796a786b386a386)) = box12268_7_gram1_run0 := by decide +kernel

private def box12268_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_7_gram1_run0.bind (run row12268Orientation.signs 3 0xa194a18381a2))).map Grid.toRows)
private def box12268_7_gram1_run32 : Option (Grid 12) := box12268_7_gram1_run32Rows.map Grid.ofRows
private theorem box12268_7_gram1_run32_eq : (box12268_7_gram1_run0.bind (run row12268Orientation.signs 3 0xa194a18381a2)) = box12268_7_gram1_run32 := by decide +kernel

private theorem box12268_7_gram1_run : box12268_7_gram0_left.bind (run row12268Orientation.signs 35 0xa194a18381a2a9212130321091a4a194a9b291b2a1322130321032a8a3b7a786928682b5b28586a3b1838173213032a8a3b7a78682b5b28586a3a3b782a68796a786b386a386) = box12268_7_gram1_run32 :=
  run_from_eq row12268Orientation.signs 32 3 0xa194a18381a2a9212130321091a4a194a9b291b2a1322130321032a8a3b7a786928682b5b28586a3b1838173213032a8a3b7a78682b5b28586a3a3b782a68796a786b386a386 box12268_7_gram1_run0_eq (box12268_7_gram1_run32_eq)

def box12268_7_gram1 : Tree 12 := .close 35 0xa194a18381a2a9212130321091a4a194a9b291b2a1322130321032a8a3b7a786928682b5b28586a3b1838173213032a8a3b7a78682b5b28586a3a3b782a68796a786b386a386
theorem box12268_7_gram1_checked : box12268_7_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box12268_7_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
