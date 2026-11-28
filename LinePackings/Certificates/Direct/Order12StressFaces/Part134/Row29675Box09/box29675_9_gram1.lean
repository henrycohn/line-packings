module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

/-! # Gram checks for row 29675 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram0_left.bind (run row29675Orientation.signs 32 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b051973121307310321064a7b1857184618365b296b154818371502176a0213073103210b29881b521b5b185718461839782968261826082b89192813281835180418721))).map Grid.toRows)
private def box29675_9_gram1_run0 : Option (Grid 12) := box29675_9_gram1_run0Rows.map Grid.ofRows
private theorem box29675_9_gram1_run0_eq : (box29675_9_gram0_left.bind (run row29675Orientation.signs 32 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b051973121307310321064a7b1857184618365b296b154818371502176a0213073103210b29881b521b5b185718461839782968261826082b89192813281835180418721)) = box29675_9_gram1_run0 := by decide +kernel

private def box29675_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram1_run0.bind (run row29675Orientation.signs 21 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b0519731))).map Grid.toRows)
private def box29675_9_gram1_run32 : Option (Grid 12) := box29675_9_gram1_run32Rows.map Grid.ofRows
private theorem box29675_9_gram1_run32_eq : (box29675_9_gram1_run0.bind (run row29675Orientation.signs 21 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b0519731)) = box29675_9_gram1_run32 := by decide +kernel

private theorem box29675_9_gram1_run : box29675_9_gram0_left.bind (run row29675Orientation.signs 53 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b051973121307310321064a7b1857184618365b296b154818371502176a0213073103210b29881b521b5b185718461839782968261826082b89192813281835180418721) = box29675_9_gram1_run32 :=
  run_from_eq row29675Orientation.signs 32 21 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b051973121307310321064a7b1857184618365b296b154818371502176a0213073103210b29881b521b5b185718461839782968261826082b89192813281835180418721 box29675_9_gram1_run0_eq (box29675_9_gram1_run32_eq)

def box29675_9_gram1 : Tree 12 := .close 53 0x312021b7b791b781b2618741b7a6617271627691ba406184618396b164918371b851b4516451b051973121307310321064a7b1857184618365b296b154818371502176a0213073103210b29881b521b5b185718461839782968261826082b89192813281835180418721
theorem box29675_9_gram1_checked : box29675_9_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
