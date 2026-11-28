module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

/-! # Gram checks for row 29675 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram0_left.bind (run row29675Orientation.signs 32 0x321021b7b7a676b1b791b781b8519721b7a0ba4021b5b485b185718461839782b76292b154818371b851b0515021213073103210b29881b521b5b18571846182b891928132818721))).map Grid.toRows)
private def box29675_12_gram1_run0 : Option (Grid 12) := box29675_12_gram1_run0Rows.map Grid.ofRows
private theorem box29675_12_gram1_run0_eq : (box29675_12_gram0_left.bind (run row29675Orientation.signs 32 0x321021b7b7a676b1b791b781b8519721b7a0ba4021b5b485b185718461839782b76292b154818371b851b0515021213073103210b29881b521b5b18571846182b891928132818721)) = box29675_12_gram1_run0 := by decide +kernel

private def box29675_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram1_run0.bind (run row29675Orientation.signs 4 0x321021b7b7a676b1))).map Grid.toRows)
private def box29675_12_gram1_run32 : Option (Grid 12) := box29675_12_gram1_run32Rows.map Grid.ofRows
private theorem box29675_12_gram1_run32_eq : (box29675_12_gram1_run0.bind (run row29675Orientation.signs 4 0x321021b7b7a676b1)) = box29675_12_gram1_run32 := by decide +kernel

private theorem box29675_12_gram1_run : box29675_12_gram0_left.bind (run row29675Orientation.signs 36 0x321021b7b7a676b1b791b781b8519721b7a0ba4021b5b485b185718461839782b76292b154818371b851b0515021213073103210b29881b521b5b18571846182b891928132818721) = box29675_12_gram1_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x321021b7b7a676b1b791b781b8519721b7a0ba4021b5b485b185718461839782b76292b154818371b851b0515021213073103210b29881b521b5b18571846182b891928132818721 box29675_12_gram1_run0_eq (box29675_12_gram1_run32_eq)

def box29675_12_gram1 : Tree 12 := .close 36 0x321021b7b7a676b1b791b781b8519721b7a0ba4021b5b485b185718461839782b76292b154818371b851b0515021213073103210b29881b521b5b18571846182b891928132818721
theorem box29675_12_gram1_checked : box29675_12_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
