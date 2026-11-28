module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box06.Bounds

/-! # Gram checks for row 12268 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_6_gram0_left.bind (run row12268Orientation.signs 32 0x21b9b19791a4b183a18381a221303210a3b7a194a9b291b22130321032a8a786928682b5b28586a3b1838173213032a8a3b782b5b28582a68796a786b386a386))).map Grid.toRows)
private def box12268_6_gram1_run0 : Option (Grid 12) := box12268_6_gram1_run0Rows.map Grid.ofRows
private theorem box12268_6_gram1_run0_eq : (box12268_6_gram0_left.bind (run row12268Orientation.signs 32 0x21b9b19791a4b183a18381a221303210a3b7a194a9b291b22130321032a8a786928682b5b28586a3b1838173213032a8a3b782b5b28582a68796a786b386a386)) = box12268_6_gram1_run0 := by decide +kernel

private theorem box12268_6_gram1_run : box12268_6_gram0_left.bind (run row12268Orientation.signs 32 0x21b9b19791a4b183a18381a221303210a3b7a194a9b291b22130321032a8a786928682b5b28586a3b1838173213032a8a3b782b5b28582a68796a786b386a386) = box12268_6_gram1_run0 :=
  box12268_6_gram1_run0_eq

def box12268_6_gram1 : Tree 12 := .close 32 0x21b9b19791a4b183a18381a221303210a3b7a194a9b291b22130321032a8a786928682b5b28586a3b1838173213032a8a3b782b5b28582a68796a786b386a386
theorem box12268_6_gram1_checked : box12268_6_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12268_6_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
