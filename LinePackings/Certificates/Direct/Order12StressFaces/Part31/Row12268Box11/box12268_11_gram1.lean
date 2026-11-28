module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.Bounds

/-! # Gram checks for row 12268 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram0_left.bind (run row12268Orientation.signs 32 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a87296a986928682b5b28591a4a194a18381736173a86391b2a962213063a832a887a6928682b5b28586a3b1838173a86364a863a8a3b782a68796a786b386a386))).map Grid.toRows)
private def box12268_11_gram1_run0 : Option (Grid 12) := box12268_11_gram1_run0Rows.map Grid.ofRows
private theorem box12268_11_gram1_run0_eq : (box12268_11_gram0_left.bind (run row12268Orientation.signs 32 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a87296a986928682b5b28591a4a194a18381736173a86391b2a962213063a832a887a6928682b5b28586a3b1838173a86364a863a8a3b782a68796a786b386a386)) = box12268_11_gram1_run0 := by decide +kernel

private def box12268_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram1_run0.bind (run row12268Orientation.signs 13 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a8))).map Grid.toRows)
private def box12268_11_gram1_run32 : Option (Grid 12) := box12268_11_gram1_run32Rows.map Grid.ofRows
private theorem box12268_11_gram1_run32_eq : (box12268_11_gram1_run0.bind (run row12268Orientation.signs 13 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a8)) = box12268_11_gram1_run32 := by decide +kernel

private theorem box12268_11_gram1_run : box12268_11_gram0_left.bind (run row12268Orientation.signs 45 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a87296a986928682b5b28591a4a194a18381736173a86391b2a962213063a832a887a6928682b5b28586a3b1838173a86364a863a8a3b782a68796a786b386a386) = box12268_11_gram1_run32 :=
  run_from_eq row12268Orientation.signs 32 13 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a87296a986928682b5b28591a4a194a18381736173a86391b2a962213063a832a887a6928682b5b28586a3b1838173a86364a863a8a3b782a68796a786b386a386 box12268_11_gram1_run0_eq (box12268_11_gram1_run32_eq)

def box12268_11_gram1 : Tree 12 := .close 45 0x71a661a4a194a18391b2b1a281a2a962613292712130321032a87296a986928682b5b28591a4a194a18381736173a86391b2a962213063a832a887a6928682b5b28586a3b1838173a86364a863a8a3b782a68796a786b386a386
theorem box12268_11_gram1_checked : box12268_11_gram1.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
