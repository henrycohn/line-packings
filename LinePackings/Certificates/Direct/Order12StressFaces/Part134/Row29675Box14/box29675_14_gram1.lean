module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

/-! # Gram checks for row 29675 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram0_left.bind (run row29675Orientation.signs 27 0x76212130321021b721b5b185618371b2b7627632b7818371b85173103210b29881b521b5b1857184b79297826182b891928132818721))).map Grid.toRows)
private def box29675_14_gram1_run0 : Option (Grid 12) := box29675_14_gram1_run0Rows.map Grid.ofRows
private theorem box29675_14_gram1_run0_eq : (box29675_14_gram0_left.bind (run row29675Orientation.signs 27 0x76212130321021b721b5b185618371b2b7627632b7818371b85173103210b29881b521b5b1857184b79297826182b891928132818721)) = box29675_14_gram1_run0 := by decide +kernel

private theorem box29675_14_gram1_run : box29675_14_gram0_left.bind (run row29675Orientation.signs 27 0x76212130321021b721b5b185618371b2b7627632b7818371b85173103210b29881b521b5b1857184b79297826182b891928132818721) = box29675_14_gram1_run0 :=
  box29675_14_gram1_run0_eq

def box29675_14_gram1 : Tree 12 := .close 27 0x76212130321021b721b5b185618371b2b7627632b7818371b85173103210b29881b521b5b1857184b79297826182b891928132818721
theorem box29675_14_gram1_checked : box29675_14_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
