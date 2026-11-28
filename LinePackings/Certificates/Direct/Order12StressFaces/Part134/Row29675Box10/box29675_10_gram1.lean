module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

/-! # Gram checks for row 29675 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram0_left.bind (run row29675Orientation.signs 32 0xb271b761b26176212130321021b6b7a661727691ba4021306184618396b18371b4516451b05197317310321064a721b5b1857184618365b254818371502176a07310b29881b57184978296826182b891928132818721))).map Grid.toRows)
private def box29675_10_gram1_run0 : Option (Grid 12) := box29675_10_gram1_run0Rows.map Grid.ofRows
private theorem box29675_10_gram1_run0_eq : (box29675_10_gram0_left.bind (run row29675Orientation.signs 32 0xb271b761b26176212130321021b6b7a661727691ba4021306184618396b18371b4516451b05197317310321064a721b5b1857184618365b254818371502176a07310b29881b57184978296826182b891928132818721)) = box29675_10_gram1_run0 := by decide +kernel

private def box29675_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram1_run0.bind (run row29675Orientation.signs 11 0xb271b761b26176212130321021b6b7a661727691ba40))).map Grid.toRows)
private def box29675_10_gram1_run32 : Option (Grid 12) := box29675_10_gram1_run32Rows.map Grid.ofRows
private theorem box29675_10_gram1_run32_eq : (box29675_10_gram1_run0.bind (run row29675Orientation.signs 11 0xb271b761b26176212130321021b6b7a661727691ba40)) = box29675_10_gram1_run32 := by decide +kernel

private theorem box29675_10_gram1_run : box29675_10_gram0_left.bind (run row29675Orientation.signs 43 0xb271b761b26176212130321021b6b7a661727691ba4021306184618396b18371b4516451b05197317310321064a721b5b1857184618365b254818371502176a07310b29881b57184978296826182b891928132818721) = box29675_10_gram1_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xb271b761b26176212130321021b6b7a661727691ba4021306184618396b18371b4516451b05197317310321064a721b5b1857184618365b254818371502176a07310b29881b57184978296826182b891928132818721 box29675_10_gram1_run0_eq (box29675_10_gram1_run32_eq)

def box29675_10_gram1 : Tree 12 := .close 43 0xb271b761b26176212130321021b6b7a661727691ba4021306184618396b18371b4516451b05197317310321064a721b5b1857184618365b254818371502176a07310b29881b57184978296826182b891928132818721
theorem box29675_10_gram1_checked : box29675_10_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
