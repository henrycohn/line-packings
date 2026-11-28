module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram454_right.bind (run row27686Orientation.signs 32 0xb87585b4b584b7938793b4938493b78398738573974385a175a154a1a4719741b3a8b39898a387a3a173a9439143a471a371537143717341a9314375917475a371a3a17354a173a1a471a371))).map Grid.toRows)
private def box27686_24_gram496_run0 : Option (Grid 12) := box27686_24_gram496_run0Rows.map Grid.ofRows
private theorem box27686_24_gram496_run0_eq : (box27686_24_gram454_right.bind (run row27686Orientation.signs 32 0xb87585b4b584b7938793b4938493b78398738573974385a175a154a1a4719741b3a8b39898a387a3a173a9439143a471a371537143717341a9314375917475a371a3a17354a173a1a471a371)) = box27686_24_gram496_run0 := by decide +kernel

private def box27686_24_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram496_run0.bind (run row27686Orientation.signs 6 0xb87585b4b584b7938793b493))).map Grid.toRows)
private def box27686_24_gram496_run32 : Option (Grid 12) := box27686_24_gram496_run32Rows.map Grid.ofRows
private theorem box27686_24_gram496_run32_eq : (box27686_24_gram496_run0.bind (run row27686Orientation.signs 6 0xb87585b4b584b7938793b493)) = box27686_24_gram496_run32 := by decide +kernel

private theorem box27686_24_gram496_run : box27686_24_gram454_right.bind (run row27686Orientation.signs 38 0xb87585b4b584b7938793b4938493b78398738573974385a175a154a1a4719741b3a8b39898a387a3a173a9439143a471a371537143717341a9314375917475a371a3a17354a173a1a471a371) = box27686_24_gram496_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb87585b4b584b7938793b4938493b78398738573974385a175a154a1a4719741b3a8b39898a387a3a173a9439143a471a371537143717341a9314375917475a371a3a17354a173a1a471a371 box27686_24_gram496_run0_eq (box27686_24_gram496_run32_eq)

def box27686_24_gram496 : Tree 12 := .close 38 0xb87585b4b584b7938793b4938493b78398738573974385a175a154a1a4719741b3a8b39898a387a3a173a9439143a471a371537143717341a9314375917475a371a3a17354a173a1a471a371
theorem box27686_24_gram496_checked : box27686_24_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram496_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
